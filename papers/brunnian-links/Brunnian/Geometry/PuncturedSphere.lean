module

public import Brunnian.Partner.Stereographic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Puncturing the coordinate sphere at any point

We transport a Euclidean reflection through the change of norms on the
ambient coordinate space. The reflection preserves the supporting
coordinate plane, also in the degenerate case of coincident poles.
-/

@[expose] public section
noncomputable section
namespace Brunnian.SphericalCharts

open Set Function Submodule
open scoped ContDiff RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 10)

def euclid : V ≃L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 10 => ℝ)).symm

variable {n : ℕ} {m : Fin 10} {x p q : V}

theorem norm_plane (hx : x ∈ plane n) : ‖euclid x‖ ^ 2 = squareSum 0 n x := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold squareSum
  apply Finset.sum_congr rfl
  intro i _
  change ‖x i‖ ^ 2 = _
  by_cases hi : i.val < n
  · simp [hi,Real.norm_eq_abs]
  · simp [hi,hx i (le_of_not_gt hi)]

theorem norm_sphere (hx : x ∈ sphere n) : ‖euclid x‖ = 1 := by
  have eq := (norm_plane hx.1).trans hx.2
  nlinarith [norm_nonneg (euclid x)]

def swapPoles (p q : V) (x : V) : V :=
  euclid.symm ((ℝ ∙ (euclid p - euclid q))ᗮ.reflection (euclid x))

theorem swap_smooth (p q : V) : ContDiff ℝ ∞ (swapPoles p q) :=
  euclid.symm.contDiff.comp ((ℝ ∙ (euclid p - euclid q))ᗮ.reflection.contDiff.comp
    euclid.contDiff)

theorem swap_involutive (p q : V) : Involutive (swapPoles p q) := by
  intro x
  simp only [swapPoles,ContinuousLinearEquiv.apply_symm_apply,
    reflection_reflection,ContinuousLinearEquiv.symm_apply_apply]

theorem swap_point (hp : p ∈ sphere n) (hq : q ∈ sphere n) : swapPoles p q p = q := by
  rw [swapPoles,reflection_sub ((norm_sphere hp).trans (norm_sphere hq).symm),
    ContinuousLinearEquiv.symm_apply_apply]

theorem swap_plane (hp : p ∈ plane n) (hq : q ∈ plane n) (hx : x ∈ plane n) :
    swapPoles p q x ∈ plane n := by
  intro i hi
  rw [swapPoles,reflection_orthogonal_apply,reflection_singleton_apply]
  simp [euclid,hp i hi,hq i hi,hx i hi]

theorem swap_diff (hp : p ∈ sphere n) (hq : q ∈ sphere n) :
    IsDiff (swapPoles p q) (sphere n) (sphere n) := by
  have hm : MapsTo (swapPoles p q) (sphere n) (sphere n) := by
    intro x hx
    have h := swap_plane hp.1 hq.1 hx.1
    refine ⟨h,?_⟩
    rw [← norm_plane h,swapPoles,ContinuousLinearEquiv.apply_symm_apply,
      LinearIsometryEquiv.norm_map,norm_sphere hx,one_pow]
  have s := swap_smooth p q
  exact ⟨⟨hm,.of_contDiff s,_,fun _ _ => swap_involutive p q _,.of_contDiff s⟩,
    fun _ hy => ⟨_,hm hy,swap_involutive p q _⟩⟩

def south (m : Fin 10) : V := fun i => if i = m then -1 else 0

theorem south_mem (m : Fin 10) : south m ∈ sphere m.val := by
  refine ⟨fun i hi => ite_eq_right (by omega),?_⟩
  rw [split_sum]
  have z : scale m (south m) = 0 := by
    unfold scale squareSum
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : i.val < m.val
    · simp [south,h,show i ≠ m by omega]
    · simp [h]
  simp [z,south]

theorem south_eq (hx : x ∈ sphere m.val) (h : x ∉ patch m 1) : x = south m := by
  change ¬ 0 < 1 + 1 * x m at h
  have a := hx.2
  rw [split_sum] at a
  have e : x m = -1 := by nlinarith [pos m x]
  have z : scale m x = 0 := by rw [e] at a; linarith
  unfold scale squareSum at z
  have hZ := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
    split
    · exact sq_nonneg _
    · exact le_rfl)).mp z
  funext i
  rcases lt_trichotomy i.val m.val with hl | he | hg
  · have t := hZ i (Finset.mem_univ i)
    simp [hl] at t
    simp [south,show i ≠ m by omega,t]
  · simp [south,Fin.ext he,e]
  · simp [south,show i ≠ m by omega,hx.1 i (by omega)]

theorem south_patch (m : Fin 10) :
    sphere m.val \ {south m} = sphere m.val ∩ patch m 1 := by
  ext x
  constructor
  · exact fun h => ⟨h.1,by_contra fun e => h.2 (south_eq h.1 e)⟩
  · intro h
    refine ⟨h.1,?_⟩
    rintro (rfl : x = south m)
    have := h.2
    simp [patch,south] at this

/-- Stereographic projection centered at the given point. -/
theorem punctured_sphere (hn : n < 10) (hp : p ∈ sphere n) :
    Diffeomorphic (sphere n \ {p}) (plane n) := by
  let m : Fin 10 := ⟨n,hn⟩
  have hs : south m ∈ sphere n := south_mem m
  have h := (swap_diff hp hs).sdiff (singleton_subset_iff.mpr hp)
    (image_singleton.trans (congrArg (fun y => ({y} : Region)) (swap_point hp hs)))
  change IsDiff _ _ (sphere m.val \ {south m}) at h
  rw [south_patch] at h
  exact ⟨_,(chart m (a := 1) (by norm_num)).comp h⟩

end Brunnian.SphericalCharts
