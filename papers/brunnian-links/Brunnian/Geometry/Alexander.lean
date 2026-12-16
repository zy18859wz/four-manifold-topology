module

public import Brunnian.Geometry.Ambient
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Alexander's trick, relative to the entire boundary

Extend by the identity in the coordinate plane. The displacement in the
rescaled map has norm at most 2 |t|, even if the normalized point leaves
the ball. This proves joint continuity at time zero without any regularity
of the homeomorphism beyond continuity.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Filter Topology

namespace Alexander

variable {x : V} {f g : V → V} {t : ℝ}

theorem bounded (hx : x ∈ disk 4) : ‖x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  by_cases he : i.val < 4
  · let F := fun j : Fin 10 => if 0 ≤ j.val ∧ j.val < 4 then x j ^ 2 else 0
    have a : F i ≤ squareSum 0 4 x :=
      Finset.single_le_sum (f := F) (fun j _ => by unfold F; split <;> positivity)
        (Finset.mem_univ i)
    have b : x i ^ 2 ≤ 1 := by simpa [F,he] using a.trans hx.2
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  simp [hx.1 i (not_lt.mp he)]

theorem scale_plane (hx : x ∈ plane 4) (t : ℝ) : t • x ∈ plane 4 :=
  fun i hi => by simp [hx i hi]

theorem scaled (x : V) (t : ℝ) : squareSum 0 4 (t • x) = t^2 * squareSum 0 4 x := by
  unfold squareSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp [mul_pow]

theorem scale_ball (ht : t ∈ Times) (hx : x ∈ disk 4) : t • x ∈ disk 4 := by
  refine ⟨scale_plane hx.1 _,?_⟩
  rw [scaled]
  exact (mul_le_of_le_one_right (sq_nonneg _) hx.2).trans (by nlinarith [ht.1,ht.2])

theorem closed_plane : IsClosed (plane 4) := by
  have eq : plane 4 = ⋂ j : Fin 10, ⋂ _ : 4 ≤ j.val, {x : V | x j = 0} := by
    ext x
    simp [plane]
  rw [eq]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply j) continuous_const

theorem continuous_square : Continuous (squareSum 0 4) := by
  unfold squareSum
  apply continuous_finsetSum
  intro i _
  split <;> fun_prop

open Classical in
def extend (f : V → V) (x : V) := if x ∈ disk 4 then f x else x

theorem extend_in (f : V → V) (h : x ∈ disk 4) : extend f x = f x := by simp [extend,h]

theorem extend_out (f : V → V) (h : x ∉ disk 4) : extend f x = x := by simp [extend,h]

theorem extend_large (he : EqOn f id (sphere 3)) (h : 1 ≤ squareSum 0 4 x) :
    extend f x = x := by
  by_cases a : x ∈ disk 4
  · rw [extend_in _ a]
    exact he ⟨a.1,le_antisymm a.2 h⟩
  exact extend_out _ a

theorem continuous_extend (hf : TopIso f (disk 4) (disk 4)) (he : EqOn f id (sphere 3)) :
    ContinuousOn (extend f) (plane 4) := by
  let W := plane 4 ∩ {x | 1 ≤ squareSum 0 4 x}
  have a : IsClosed (disk 4) :=
    closed_plane.inter (isClosed_le continuous_square continuous_const)
  have b : IsClosed W := closed_plane.inter (isClosed_le continuous_const continuous_square)
  have eq : disk 4 ∪ W = plane 4 :=
    Subset.antisymm (union_subset (fun _ h => h.1) inter_subset_left)
      (fun x hx => (le_total (squareSum 0 4 x) 1).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩))
  rw [← eq]
  exact (hf.continuous.congr (fun _ hx => extend_in _ hx)).union_of_isClosed
    (continuousOn_id.congr (fun _ hx => extend_large he hx.2)) a b

theorem extend_inv (hf : TopIso f (disk 4) (disk 4)) (hl : LeftInvOn g f (disk 4))
    (x : V) : extend g (extend f x) = x := by
  by_cases hx : x ∈ disk 4
  · rw [extend_in f hx,extend_in g (hf.maps hx),hl hx]
  rw [extend_out _ hx,extend_out _ hx]

theorem bound (hf : TopIso f (disk 4) (disk 4)) (x : V) : ‖extend f x - x‖ ≤ 2 := by
  by_cases h : x ∈ disk 4
  · rw [extend_in _ h]
    exact (norm_sub_le _ _).trans (by linarith [bounded (hf.maps h),bounded h])
  rw [extend_out _ h]
  simp

def shift (f : V → V) (z : ℝ × V) := z.1 • (extend f (z.1⁻¹ • z.2) - z.1⁻¹ • z.2)
def F (f : V → V) (z : ℝ × V) : ℝ × V := (z.1,z.2 + shift f z)

theorem continuous_shift (hf : TopIso f (disk 4) (disk 4)) (he : EqOn f id (sphere 3)) :
    ContinuousOn (shift f) (TrackSpace (disk 4)) := by
  intro z hz
  by_cases a : z.1 = 0
  · have h : Continuous (fun w : ℝ × V => ‖w.1‖ * 2) := by fun_prop
    have b : Tendsto (fun w : ℝ × V => ‖w.1‖ * 2) (𝓝[TrackSpace (disk 4)] z) (𝓝 0) := by
      simpa [a] using (h.continuousWithinAt (s := TrackSpace (disk 4)) (x := z)).tendsto
    have e : shift f z = 0 := by simp [shift,a]
    rw [ContinuousWithinAt,e]
    apply squeeze_zero_norm _ b
    intro w
    rw [shift,norm_smul]
    exact mul_le_mul_of_nonneg_left (bound hf _) (norm_nonneg _)
  · let k := fun w : ℝ × V => w.1⁻¹ • w.2
    have hk : ContinuousWithinAt k (TrackSpace (disk 4)) z :=
      (continuous_fst.continuousWithinAt.inv₀ a).smul continuous_snd.continuousWithinAt
    have hm : MapsTo k (TrackSpace (disk 4)) (plane 4) := fun _ h => scale_plane h.2.1 _
    exact continuous_fst.continuousWithinAt.smul
      (((continuous_extend hf he (k z) (hm hz)).comp hk hm).sub hk)

theorem start (f : V → V) (x : V) : F f (0,x) = (0,x) := by simp [F,shift]

theorem positive (f : V → V) (ht : t ≠ 0) (x : V) :
    F f (t,x) = (t,t • extend f (t⁻¹ • x)) := by
  simp [F,shift,smul_sub,smul_inv_smul₀ ht]

theorem track (hf : TopIso f (disk 4) (disk 4)) (he : EqOn f id (sphere 3)) :
    TrackMap false (disk 4) (F f) := by
  refine ⟨?_,fun _ _ => rfl,continuousOn_fst.prodMk (continuousOn_snd.add
    (continuous_shift hf he)),by simp⟩
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  by_cases h : t = 0
  · subst t
    rw [start]
    exact ⟨ht,hx⟩
  rw [positive _ h]
  refine ⟨ht,?_⟩
  change t • extend f (t⁻¹ • x) ∈ disk 4
  by_cases k : t⁻¹ • x ∈ disk 4
  · rw [extend_in _ k]
    exact scale_ball ht (hf.maps k)
  rwa [extend_out _ k,smul_inv_smul₀ h]

theorem inverse (hf : TopIso f (disk 4) (disk 4)) (hl : LeftInvOn g f (disk 4)) :
    LeftInvOn (F g) (F f) (TrackSpace (disk 4)) := by
  rintro ⟨t,x⟩ _
  by_cases h : t = 0
  · subst t
    rw [start,start]
  rw [positive _ h,positive _ h,inv_smul_smul₀ h,extend_inv hf hl,smul_inv_smul₀ h]

theorem fixed (he : EqOn f id (sphere 3)) (ht : t ∈ Times) (hx : x ∈ sphere 3) :
    F f (t,x) = (t,x) := by
  by_cases h : t = 0
  · subst t
    exact start _ _
  have b : 1 ≤ squareSum 0 4 (t⁻¹ • x) := by
    rw [scaled,show squareSum 0 4 x = 1 from hx.2,mul_one]
    have ht' : 1 ≤ t⁻¹ := one_le_inv₀ (lt_of_le_of_ne ht.1 (Ne.symm h)) |>.mpr ht.2
    nlinarith
  rw [positive _ h,extend_large he b,smul_inv_smul₀ h]

end Alexander

theorem alexander_trick {p : V → V} (h : TopIso p (disk 4) (disk 4))
    (he : EqOn p id (sphere 3)) :
    ∃ H : Motion false (disk 4) (sphere 3), EqOn H.last p (disk 4) := by
  obtain ⟨g,hg,hl,hr⟩ := h.inverse_exists
  have ge : EqOn g id (sphere 3) := by
    intro x hx
    have a := hl (show x ∈ disk 4 from ⟨hx.1,hx.2.le⟩)
    rwa [he hx] at a
  let H : Motion false (disk 4) (sphere 3) :=
    ⟨Alexander.F p,Alexander.F g,Alexander.track h he,Alexander.track hg ge,
      Alexander.inverse h hl,Alexander.inverse hg hr,fun x _ => Alexander.start p x,
      fun _ ht _ hx => Alexander.fixed he ht hx⟩
  refine ⟨H,fun x hx => ?_⟩
  change (Alexander.F p (1,x)).2 = _
  rw [Alexander.positive _ one_ne_zero]
  simp [Alexander.extend_in p hx]

end Brunnian
