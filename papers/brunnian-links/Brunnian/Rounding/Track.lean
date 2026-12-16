module

public import Brunnian.Rounding.Box
public import Brunnian.Rounding.Graph

/-!
# Lifting a vertical motion to the attaching circle
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend

open Set Function Relative.Fibers

variable {s d D : ℝ} {z : V} {F G : ℝ → ℝ → ℝ → ℝ}

def action (s : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (z : V) :=
  place s (acrossGap s z) (F t (acrossGap s z) (alongGap s z)) (angle z)

def track (s : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (p : ℝ × V) := (p.1,action s F p.1 p.2)

def Bounded (D : ℝ) (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Times, ∀ x y, |y| ≤ D → |F t x y| ≤ D

theorem action_in (hs : s^2 = 1) (hD : D < 1) (b : Bounded D F) {t : ℝ} (ht : t ∈ Times)
    (hz : z ∈ box s D) : action s F t z ∈ box s D :=
  place_box hs hD hz.2.1 (b t ht _ _ hz.2.2) (angle_circle (box_pos hD hz))

theorem action_axes (hs : s^2 = 1) (hD : D < 1) (b : Bounded D F) {t : ℝ} (ht : t ∈ Times)
    (hz : z ∈ box s D) :
    acrossGap s (action s F t z) = acrossGap s z ∧
    alongGap s (action s F t z) = F t (acrossGap s z) (alongGap s z) ∧
    angle (action s F t z) = angle z := by
  have p := radius_pos hD hz.2.1 (b t ht (acrossGap s z) _ hz.2.2)
  have a := angle_circle (box_pos hD hz)
  exact ⟨place_across hs p a,place_along hs p a,angle_polar p a _⟩

theorem tracks_cancel (hs : s^2 = 1) (hD : D < 1) (b : Bounded D F)
    (e : ∀ t ∈ Times, ∀ x y, G t x (F t x y) = y) :
    LeftInvOn (track s G) (track s F) (TrackSpace (box s D)) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  obtain ⟨l,m,r⟩ := action_axes hs hD b ht hz
  refine Prod.ext rfl ?_
  change place s (acrossGap s (action s F t z))
    (G t (acrossGap s (action s F t z)) (alongGap s (action s F t z)))
    (angle (action s F t z)) = z
  rw [l,m,r,e t ht,place_here hs (box_pos hD hz) hz.1]

set_option maxHeartbeats 600000 in
theorem tracks (hs : s^2 = 1) (hD : D < 1) (b : Bounded D F)
    (c : ContinuousOn (fun z : ℝ × V => F z.1 (acrossGap s z.2) (alongGap s z.2))
      (TrackSpace (box s D))) :
    TrackMap false (box s D) (track s F) := by
  refine ⟨fun _ h => ⟨h.1,action_in hs hD b h.1 h.2⟩,fun _ _ => rfl,?_,by simp⟩
  have ca := (angle_smooth (A := box s D) (fun _ h => box_pos hD h)).continuousOn
  have k := ca.comp (continuousOn_snd (s := TrackSpace (box s D))) (fun _ h => h.2)
  exact continuousOn_fst.prodMk (place_cont.comp_continuousOn
    ((((across_sm s).continuous.comp continuous_snd).continuousOn.prodMk c).prodMk k))

namespace Graph

variable (q : Graph d)

theorem bound (hd : d ≤ D) : Bounded D q.forward ∧ Bounded D q.backward := by
  have a (t) (ht : t ∈ Times) (x y) (hy : |y| ≤ D) :
      |q.forward t x y| ≤ D ∧ |q.backward t x y| ≤ D := by
    rcases le_total |y| d with h|h
    · exact ⟨(q.limits ht x h).1.trans hd,(q.limits ht x h).2.trans hd⟩
    rw [forward,backward,send_fixed (q.low_mem _) h,send_fixed (q.mid_mem ht _) h]
    exact ⟨hy,hy⟩
  exact ⟨fun _ t _ _ h => (a _ t _ _ h).1,fun _ t _ _ h => (a _ t _ _ h).2⟩

theorem track_maps (hs : s^2 = 1) (hd : d ≤ D) (hD : D < 1) :
    TrackMap false (box s D) (track s q.forward) ∧
    TrackMap false (box s D) (track s q.backward) := by
  let S := TrackSpace (box s D)
  have a : ContinuousOn (fun z : ℝ × V => low d (acrossGap s z.2)) S :=
    ((low_cont _).comp ((across_sm _).continuous.comp continuous_snd)).continuousOn
  have b : ContinuousOn (fun z : ℝ × V => q.mid z.1 (acrossGap s z.2)) S :=
    (q.mid_cont.comp (continuous_fst.prodMk ((across_sm _).continuous.comp continuous_snd))).continuousOn
  have c : ContinuousOn (fun z : ℝ × V => alongGap s z.2) S :=
    ((along_sm _).continuous.comp continuous_snd).continuousOn
  exact ⟨tracks hs hD (q.bound hd).1 (send_continuous a b c (fun _ _ => q.low_mem _)),
    tracks hs hD (q.bound hd).2 (send_continuous b a c (fun _ h => q.mid_mem h.1 _))⟩

def sweep (hs : s^2 = 1) (hd : d ≤ D) (hD : D < 1) :
    Motion false (box s D) (box s D \ window s d) where
  F := track s q.forward
  G := track s q.backward
  forward := (q.track_maps hs hd hD).1
  backward := (q.track_maps hs hd hD).2
  left := tracks_cancel hs hD (q.bound hd).1 (fun _ => q.inverse)
  right := tracks_cancel hs hD (q.bound hd).2 (fun _ => q.undo)
  start := by
    intro z hz
    refine Prod.ext rfl ?_
    change action s q.forward 0 z = z
    rw [action,q.start,place_here hs (box_pos hD hz) hz.1]
  fixed := by
    intro t _ z hz
    refine Prod.ext rfl ?_
    change action s q.forward t z = z
    have e : d/2 ≤ |acrossGap s z| ∨ d ≤ |alongGap s z| := by
      by_cases h : |acrossGap s z| < d
      · exact Or.inr (le_of_not_gt fun k => hz.2 ⟨h,k⟩)
      · exact Or.inl (by linarith [q.pos])
    rw [action,q.fixed_beyond t e,place_here hs (box_pos hD hz.1) hz.1.1]

theorem sweep_test (hs : s^2 = 1) (hd : d ≤ D) (hD : D < 1) (hz : z ∈ box s D) :
    let w := (q.sweep hs hd hD).last z
    (alongGap s w ≤ q.f (acrossGap s w) ↔ alongGap s z ≤ |acrossGap s z|) ∧
    (alongGap s w = q.f (acrossGap s w) ↔ alongGap s z = |acrossGap s z|) := by
  have h := action_axes hs hD (q.bound hd).1 (right_mem_Icc.mpr zero_le_one) hz
  dsimp only [Motion.last,sweep,track]
  rw [h.1,h.2.1]
  exact q.graph_test _ _

end Graph
end Brunnian.Bing.Bend
