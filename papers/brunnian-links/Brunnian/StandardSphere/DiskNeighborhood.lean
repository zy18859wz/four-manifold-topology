module

public import Brunnian.StandardSphere.Inverse
public import Brunnian.Geometry.Smooth
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Extending smooth disk data

A partition of unity extends the smooth ambient germs along a closed
set. A smooth map that fixes the closed unit ball is a local diffeomorphism
near the ball. Compactness gives a larger ball where it is injective.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Topology Filter Metric Manifold
open scoped ContDiff Manifold

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]

/-- Extend compatible values on a closed set by a smooth partition of unity. -/
theorem SmoothOn.global_extension {K : Set E} {a : E → F}
    (ha : SmoothOn a K) (hK : IsClosed K) :
    ∃ A : E → F, ContDiff ℝ ∞ A ∧ EqOn A a K := by
  classical
  let t : E → Set F := fun x => if x ∈ K then {a x} else univ
  have cv (x : E) : Convex ℝ (t x) := by
    unfold t
    split
    · exact convex_singleton (a x)
    · exact convex_univ
  have loc (x : E) : ∃ U ∈ 𝓝 x, ∃ g : E → F, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g U ∧
      ∀ y ∈ U, g y ∈ t y := by
    by_cases hx : x ∈ K
    · obtain ⟨U,ho,hu,g,hg,he⟩ := ha x hx
      refine ⟨U,ho.mem_nhds hu,g,hg.contMDiffOn,fun y hy => ?_⟩
      by_cases h : y ∈ K
      · rw [show t y = {a y} from ite_eq_left h]
        exact (he ⟨h,hy⟩).symm
      · rw [show t y = univ from ite_eq_right h]
        trivial
    · refine ⟨Kᶜ,hK.isOpen_compl.mem_nhds hx,fun _ => 0,contMDiffOn_const,fun y hy => ?_⟩
      rw [show t y = univ from ite_eq_right hy]
      trivial
  obtain ⟨A,hA⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E) cv loc
  refine ⟨A,A.contMDiff.contDiff,fun x hx => ?_⟩
  have h := hA x
  rw [show t x = {a x} from ite_eq_left hx] at h
  exact h

namespace StandardSphere.Normal

variable {P : E → E} {U : Set E}

/-- The map agrees with a smooth local diffeomorphism on its source. -/
def HasSmoothInverse (P : E → E) (x : E) : Prop :=
  ∃ j : OpenPartialHomeomorph E E, (j : E → E) = P ∧ x ∈ j.source ∧
    ContDiffOn ℝ ∞ j j.source ∧ ContDiffOn ℝ ∞ j.symm j.target

omit [FiniteDimensional ℝ E] in
theorem open_inverse (P : E → E) : IsOpen {x | HasSmoothInverse P x} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨j,hj,hx,hf,hg⟩
  exact ⟨j.source,fun y hy => ⟨j,hj,hy,hf,hg⟩,j.open_source,hx⟩

theorem inverse_near_ball (ho : IsOpen U) (hu : closedBall 0 1 ⊆ U)
    (hf : ContDiffOn ℝ ∞ P U) (he : EqOn P id (closedBall 0 1)) :
    ∃ r : ℝ, 1 < r ∧ closedBall 0 r ⊆ U ∧ InjOn P (closedBall 0 r) ∧
      ∀ x ∈ closedBall 0 r, HasSmoothInverse P x := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have diff : UniqueDiffOn ℝ (closedBall (0 : E) 1) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ one_pos)⟩
  have localInv (x : E) (hx : x ∈ closedBall 0 1) : HasSmoothInverse P x := by
    have hd := ((hf.contDiffAt (ho.mem_nhds (hu hx))).differentiableAt
      (by simp)).hasFDerivAt
    have hi := (hasFDerivAt_id (𝕜 := ℝ) x).hasFDerivWithinAt.congr he (he hx)
    rw [diff.eq hx hd.hasFDerivWithinAt hi] at hd
    exact inverse_open (e := ContinuousLinearEquiv.refl ℝ E) ho (hu hx) hf hd
  have inj : InjOn P (closedBall 0 1) := fun x hx y hy h =>
    (he hx).symm.trans (h.trans (he hy))
  have hc := isCompact_closedBall (0 : E) 1
  obtain ⟨W,ow,hw,iw⟩ := inj.exists_isOpen_superset hc
    (fun _ hx => hf.continuousOn.continuousAt (ho.mem_nhds (hu hx))) (by
      intro x hx
      obtain ⟨j,hj,hx',_,_⟩ := localInv x hx
      exact ⟨j.source,j.open_source.mem_nhds hx',hj ▸ j.injOn⟩)
  obtain ⟨δ,hδ,sub⟩ := hc.exists_cthickening_subset_open
    (ho.inter (ow.inter (open_inverse P)))
    (fun x hx => ⟨hu hx,hw hx,localInv x hx⟩)
  rw [cthickening_closedBall hδ.le zero_le_one] at sub
  exact ⟨δ+1,lt_add_of_pos_left _ hδ,fun _ hx => (sub hx).1,
    iw.mono (fun _ hx => (sub hx).2.1),fun _ hx => (sub hx).2.2⟩

end StandardSphere.Normal
end Brunnian
