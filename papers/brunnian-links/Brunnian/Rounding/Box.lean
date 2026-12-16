module

public import Brunnian.Rounding.Polar

/-! # Arbitrarily thin closed boxes around the attaching circles -/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend

open Set Function Topology Relative.Fibers

def box (s d : ℝ) : Region := {x ∈ plane 3 | |acrossGap s x| ≤ d ∧ |alongGap s x| ≤ d}
def window (s d : ℝ) : Region := {x | |acrossGap s x| < d ∧ |alongGap s x| < d}

variable {s d u v : ℝ} {x : V} {U : Region}

theorem window_open (s d : ℝ) : IsOpen (window s d) :=
  (isOpen_lt (across_sm s).continuous.abs continuous_const).inter
    (isOpen_lt (along_sm s).continuous.abs continuous_const)

theorem window_sub (s d : ℝ) : plane 3 ∩ window s d ⊆ box s d :=
  fun _ h => ⟨h.1,h.2.1.le,h.2.2.le⟩

theorem radius_pos (h : d < 1) (a : |u| ≤ d) (b : |v| ≤ d) : 0 < radius u v := by
  rw [radius]
  linarith [(abs_le.mp a).1,(abs_le.mp b).1]

theorem box_pos (h : d < 1) (b : x ∈ box s d) : 0 < fstSq x :=
  (radius_pos h b.2.1 b.2.2).trans_eq (radius_eq _ _)

theorem place_box (hs : s^2 = 1) (h : d < 1) (a : |u| ≤ d) (b : |v| ≤ d)
    (hx : x ∈ sphere 1) : place s u v x ∈ box s d := by
  have p := radius_pos h a b
  refine ⟨place_plane _ _ _ _,?_,?_⟩
  · rwa [place_across hs p hx]
  · rwa [place_along hs p hx]

theorem compact_box (hs : s^2 = 1) (h : d < 1) : IsCompact (box s d) := by
  let S := Icc (-d) d ×ˢ Icc (-d) d
  let f (y : (ℝ × ℝ) × V) := place s y.1.1 y.1.2 y.2
  have e : f '' (S ×ˢ sphere 1) = box s d := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact place_box hs h (abs_le.mpr hy.1.1) (abs_le.mpr hy.1.2) hy.2
    · intro hz
      exact ⟨((acrossGap s z,alongGap s z),angle z),
        ⟨⟨abs_le.mp hz.2.1,abs_le.mp hz.2.2⟩,angle_circle (box_pos h hz)⟩,
        place_here hs (box_pos h hz) hz.1⟩
  rw [← e]
  exact ((isCompact_Icc.prod isCompact_Icc).prod (Relative.compact_sphere 1)).image place_cont

theorem rim_window (hs : s^2 = 1) (hd : 0 < d) : panel s '' sphere 1 ⊆ window s d := by
  intro z hz
  obtain ⟨_,p,q⟩ := panel_circle.mp hz
  have a := (signed_eq hs).mpr q
  change |acrossGap s z| < d ∧ |alongGap s z| < d
  rw [acrossGap,alongGap,p,a]
  norm_num
  exact hd

theorem small_box (hs : s^2 = 1) (ho : IsOpen U) (b : panel s '' sphere 1 ⊆ U) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ box s d ⊆ U := by
  let f (y : (ℝ × ℝ) × V) := place s y.1.1 y.1.2 y.2
  have m : {(0,0)} ×ˢ sphere 1 ⊆ f ⁻¹' U := by
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    change z = (0,0) at hz
    subst z
    change place s 0 0 x ∈ U
    have e : place s 0 0 x = panel s x := by simp [place,polar,radius,axial]
    rw [e]
    exact b ⟨_,hx,rfl⟩
  obtain ⟨O,P,hO,_,a,p,k⟩ := generalized_tube_lemma isCompact_singleton
    (Relative.compact_sphere 1) (ho.preimage place_cont) m
  obtain ⟨r,hr,e⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds (a (mem_singleton _)))
  obtain ⟨d,hd,g⟩ := exists_between (lt_min hr (show (0:ℝ) < 1 from one_pos))
  obtain ⟨l,h⟩ := lt_min_iff.mp g
  refine ⟨d,hd,h,fun z hz => ?_⟩
  have c : (acrossGap s z,alongGap s z) ∈ O := by
    apply e
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    simp only [sub_zero]
    exact max_lt (hz.2.1.trans_lt l) (hz.2.2.trans_lt l)
  have v := k (show ((acrossGap s z,alongGap s z),angle z) ∈ O ×ˢ P from
    ⟨c,p (angle_circle (box_pos h hz))⟩)
  change place s (acrossGap s z) (alongGap s z) (angle z) ∈ U at v
  rwa [place_here hs (box_pos h hz) hz.1] at v

end Brunnian.Bing.Bend
