import SurfaceConcordance.FreeMalnormal
import Mathlib.GroupTheory.IndexNormal

/-! The group of a retained surface after further sums in Proposition 8.1. -/
noncomputable section
namespace SurfaceConcordance.CompactExample
open Geometric Set Sum
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Z W : Type} [TopologicalSpace Z] [T2Space Z] [TopologicalSpace W]
  {z : Z} {w : W} {k : ℕ} {P : Fin k → Type} [∀ i, TopologicalSpace (P i)] [∀ i,T2Space (P i)]
  {p : ∀ i,P i} {K : Subgroup (FundamentalGroup W w)}
  (D : Sum.Decomposition W w Z z P p K)

include D

/-- A nonidentity element of a new filled factor lies outside the old factor. -/
theorem outside_old (i : Fin k) [Nontrivial (FundamentalGroup (P i) (p i))] :
    ∃ t : FundamentalGroup W w, t ∉ K := by
  obtain ⟨b,hb⟩ := exists_ne (1 : FundamentalGroup (P i) (p i))
  let x := (D.fillSide i).fillEquiv.symm b
  refine ⟨(D.side i).hom x,?_⟩
  intro h
  obtain ⟨y,hy⟩ := D.marked.symm.le h
  obtain ⟨r,left,right⟩ := D.retraction
  have eq := congrArg r hy
  rw [left,right] at eq
  have x1 : x = 1 := D.inj_side i (by rw [← hy,eq,map_one,map_one])
  exact hb ((D.fillSide i).fillEquiv.symm.injective (by simpa [x] using x1))

/-- Distinct old-subgroup elements give distinct left cosets represented
by their products with one element of a new free factor. -/
theorem index_after_nontrivial (H : Subgroup (FundamentalGroup W w))
    [Infinite H] (inside : H ≤ K) (side : ∃ i,Nontrivial (FundamentalGroup (P i) (p i))) :
    ¬ H.Normal ∧ Infinite ((FundamentalGroup W w) ⧸ H) := by
  obtain ⟨i,hi⟩ := side
  letI := hi
  obtain ⟨t,out⟩ := outside_old D i
  constructor
  · intro norm
    letI := norm
    have h := D.normalizer_le H inside ((H.nontrivial_iff_ne_bot).mp inferInstance)
    exact out (h (H.normalizer_eq_top.symm ▸ Subgroup.mem_top t))
  · let cos (x : H) : (FundamentalGroup W w) ⧸ H := QuotientGroup.mk (x.val * t)
    apply Infinite.of_injective cos
    intro x y h
    have conj := QuotientGroup.eq.mp h
    change (x.val * t)⁻¹ * (y.val * t) ∈ H at conj
    have same : x.val⁻¹ * y.val = 1 := by
      by_contra neq
      apply out (D.malnormal t _ (K.mul_mem (K.inv_mem (inside x.property)) (inside y.property)) neq _)
      exact inside (by convert conj using 1 <;> group)
    exact Subtype.ext (inv_mul_eq_one.mp same)

end SurfaceConcordance.CompactExample
