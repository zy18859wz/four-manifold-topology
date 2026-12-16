module

public import Brunnian.Units.Stereo
public import Brunnian.Units.Capping

/-!
# Shifting the handle into one hemisphere

We shrink the three-ball factor along an explicit affine path. A relative
ambient extension gives coordinates on the complement of the smaller
handle. On the moved seam the coordinates are prescribed exactly. At the
core the motion is stationary on a neighborhood.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits
open Set Function
open scoped ContDiff

/-- Relative ambient isotopy extension for compact submanifolds, allowing
boundary on the moving manifold and a stationary compact set off the track.
Only the endpoint of the extension is needed. -/
def RelativeMotion : Prop :=
  ∀ {X A : Four}, X.Closed → A.Compact → ∀ (F : ℝ × V → V),
    SmoothOn F (Icc 0 1 ×ˢ A.pts) →
    (∀ t ∈ Icc (0:ℝ) 1, IsEmb (fun x => F (t,x)) A.pts X.pts) →
    ∀ C : Region, IsCompact C → Disjoint C (F '' (Icc 0 1 ×ˢ A.pts)) →
      ∃ (g : V → V) (U : Region), IsDiff g X.pts X.pts ∧ IsOpen U ∧ C ⊆ U ∧
        EqOn g id (U ∩ X.pts) ∧ ∀ x ∈ A.pts, g (F (0,x)) = F (1,x)

namespace Neck
open Stereo

def slot (s : ℝ) := fiberBall (-s/2) (1/4)
def plug (s : ℝ) := Round.h ∘ slot s
def room (s : ℝ) : Region := sphere 4 \ plug s '' int4 handle

theorem slot_one : slot 1 = leftHole := by
  unfold slot leftHole
  norm_num

theorem slot_neg_one : slot (-1) = rightHole := by
  unfold slot rightHole
  norm_num

variable {s : ℝ} {x y : V}

theorem abs_eq (h : s^2 = 1) : |s| = 1 := by
  rw [← Real.sqrt_sq_eq_abs,h,Real.sqrt_one]

theorem slot_emb (std : HandleFacts) (h : s^2 = 1) : IsEmb (slot s) handle (int4 handle) := by
  apply fiberBall_inside std (by norm_num)
  rw [abs_div,abs_neg,abs_eq h]
  norm_num

theorem plug_emb (std : HandleFacts) (h : s^2 = 1) : IsEmb (plug s) handle (sphere 4) :=
  Round.h_emb.comp (Partner.emb_region (slot_emb std h))

theorem plug_bound (h : s^2 = 1) (hx : x ∈ handle) : s * plug s x 2 < 0 := by
  have hm : s * x 2 ≤ 1 := (le_abs_self _).trans (by
    rw [abs_mul,abs_eq h,one_mul]
    exact ball_coord hx)
  change s * (3/5 * (-s/2 + 1/4 * x 2)) < 0
  nlinarith

theorem plug_disjoint (h : s^2 = 1) : Disjoint (plug s '' handle) (hemi s) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ hy
  exact (plug_bound h hx).not_ge hy.2

theorem plug_opposite (std : HandleFacts) (h : s^2 = 1) : plug s '' handle ⊆ hemi (-s) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨(plug_emb std h).maps hx,by rw [neg_mul]; exact neg_nonneg.mpr (plug_bound h hx).le⟩

theorem hemi_room (h : s^2 = 1) : hemi s ⊆ room s :=
  fun _ hy => ⟨hy.1,fun hp => disjoint_left.mp (plug_disjoint h) (image_mono inside_subset hp) hy⟩

theorem hemi_clear (h : s^2 = 1) : Disjoint (ball s '' disk 4) (plug s '' handle) := by
  rw [(ball_diff h).image]; exact (plug_disjoint h).symm

def move (s : ℝ) (p : ℝ × V) := fiberBall (p.1*(-s/2)) (1 - p.1*(3/4)) p.2

theorem move_smooth (s : ℝ) : ContDiff ℝ ∞ (move s) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i.val < 2
  · simp only [move,fiberBall,hi,↓reduceIte]
    fun_prop
  · by_cases ht : i.val = 2 <;> simp [move,fiberBall,hi,ht] <;> fun_prop

theorem move_emb (h : s^2 = 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    IsEmb (fun x => move s (t,x)) handle handle := by
  have hr : 0 < 1 - t*(3/4) := by linarith [ht.2]
  change IsEmb (fiberBall (t*(-s/2)) (1-t*(3/4))) handle handle
  apply fiberBall_emb hr.ne'
  apply fiberBall_maps hr.le
  rw [abs_mul,abs_of_nonneg ht.1,abs_div,abs_neg,abs_eq h,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [ht.1]

theorem move_zero (s : ℝ) (x : V) : move s (0,x) = x := by simp [move]
theorem move_one (s : ℝ) (x : V) : move s (1,x) = slot s x := by
  norm_num [move,slot]

theorem motion (r : RoundInputs) (std : HandleFacts) (m : RelativeMotion)
    (h : s^2 = 1) :
    ∃ (g : V → V) (U : Region), IsDiff g (sphere 4) (sphere 4) ∧ IsOpen U ∧ belt ⊆ U ∧
      EqOn g id (U ∩ sphere 4) ∧ EqOn (g ∘ Round.h) (plug s) handle := by
  obtain ⟨S,hs,cs⟩ := r.sphereModel
  obtain ⟨H,hh⟩ := std.model
  have hc : H.Compact := by unfold Body.Compact; rw [hh]; exact std.compact
  let F := Round.h ∘ move s
  have hm : MapsTo (move s) (Icc 0 1 ×ˢ H.pts) handle :=
    fun _ hx => (move_emb h hx.1).maps (hh.le hx.2)
  have hf : SmoothOn F (Icc 0 1 ×ˢ H.pts) :=
    Round.smooth_h.comp (SmoothOn.of_contDiff (move_smooth s)) hm
  have he (t) (ht : t ∈ Icc (0:ℝ) 1) : IsEmb (fun x => F (t,x)) H.pts S.pts := by
    rw [hh,hs]
    exact Round.h_emb.comp (move_emb h ht)
  have hd : Disjoint belt (F '' (Icc 0 1 ×ˢ H.pts)) := by
    apply disjoint_left.mpr
    rintro _ hy ⟨p,hp,rfl⟩
    have hb : belt ⊆ Round.k '' int4 cap :=
      Round.k_belt ▸ (image_mono (Round.belt_inside r.capFace) : Round.k '' belt ⊆ _)
    exact ((Round.handle_cut r.capFace).maps (hm hp)).2 (hb hy)
  obtain ⟨g,U,hg,hu,sub,fix,fit⟩ := m cs hc F hf he belt r.belt_compact hd
  rw [hs] at hg fix
  refine ⟨g,U,hg,hu,sub,fix,?_⟩
  intro x hx
  have e := fit x (hh.ge hx)
  simpa only [F,plug,comp_apply,move_zero,move_one] using e

/-- A cap with specified coordinates on the small handle face and the
unchanged round normal coordinates on a neighborhood of the zero section. -/
structure Adapted (s : ℝ) (a : V → V) : Prop where
  chart : IsDiff a cap (room s)
  seamEq : ∀ z ∈ seam, a z = plug s z
  germ : ∃ U : Region, IsOpen U ∧ belt ⊆ U ∧
    ∀ y ∈ U ∩ sphere 4, Round.ki y ∈ cap ∧ a (Round.ki y) = y

theorem adapted (r : RoundInputs) (std : HandleFacts) (m : RelativeMotion)
    (h : s^2 = 1) : ∃ a, Adapted s a := by
  obtain ⟨g,U,hg,hu,sub,fix,fit⟩ := motion r std m h
  have he : g '' (Round.h '' int4 handle) = plug s '' int4 handle := by
    rw [← image_comp,image_congr (fit.mono inside_subset)]
  have hm := hg.sdiff ((image_mono inside_subset).trans Round.h_emb.maps.image_subset) he
  refine ⟨g ∘ Round.k, hm.comp (Round.cap_cut std), ?_,?_⟩
  · intro z hz
    change g (Round.k z) = _
    rw [← Round.seam_agree hz]
    exact fit (seam_subset_handle hz)
  · let W := {y | Round.u y < 16/25}
    have hw : IsOpen W := isOpen_lt Round.smooth_u.continuous continuous_const
    refine ⟨U ∩ W,hu.inter hw,fun x hx => ⟨sub hx,?_⟩,fun y hy => ?_⟩
    · change Round.u x < 16/25
      norm_num [Round.u,squareSum02,hx.2.1,hx.2.2]
    · have ht : y ∈ Round.thin := ⟨hy.2,le_of_lt hy.1.2⟩
      exact ⟨Round.ki_maps ht,(congrArg g (Round.k_ki ht)).trans (fix ⟨hy.1.1,hy.2⟩)⟩

theorem Adapted.core {a : V → V} (c : Adapted s a) : EqOn a id belt := by
  obtain ⟨_,_,sub,hg⟩ := c.germ
  intro x hx
  have h := (hg x ⟨sub hx,Round.belt_sphere hx⟩).2
  have e := Round.ki_k hx.1
  rw [Round.k_core hx] at e
  rw [e] at h
  exact h

end Neck
end Brunnian.KnotUnits
