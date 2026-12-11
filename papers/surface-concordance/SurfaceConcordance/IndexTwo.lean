import SurfaceConcordance.SignedTarget
import Mathlib.GroupTheory.Index

/-! The obstruction vector space at an index-two subgroup in Section 8 has
exactly one nonidentity coordinate. No claim is made here about realization
of the subgroup by an embedded surface. -/
noncomputable section
namespace SurfaceConcordance.IndexTwo
variable {G : Type*} [Group G] {H : Subgroup G} (idx : H.index = 2)

include idx in
theorem selfDual (D : Label H) : reverseLabel H D = D := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep D
  exact selfDual_of_square_mem H a (Subgroup.sq_mem_of_index_two idx a)

include idx in
theorem unique_nonidentity {D E : Label H} (d : D ≠ label H 1) (e : E ≠ label H 1) : D = E := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep D
  obtain ⟨b,rfl⟩ := Quotient.exists_rep E
  have an : a ∉ H := fun h => d ((label_identity_iff H a).mpr h)
  have bn : b ∉ H := fun h => e ((label_identity_iff H b).mpr h)
  apply DoubleCoset.eq.mpr
  refine ⟨b * a⁻¹,(Subgroup.mul_mem_iff_of_index_two idx).mpr ?_,1,H.one_mem,by simp⟩
  simp [bn,an]

def uniqueCoordinate : Unique (Coordinate H) := by
  let ex := Subgroup.index_eq_two_iff_exists_notMem_and.mp idx
  let a := ex.choose
  have ha : a ∉ H := ex.choose_spec.1
  let d : Coordinate H := ⟨label H a,selfDual idx _,fun e => ha ((label_identity_iff H a).mp e)⟩
  exact ⟨⟨d⟩,fun j => Subtype.ext (unique_nonidentity idx j.property.2 d.property.2)⟩

/-- Evaluate the obstruction vector on its unique nonidentity coordinate. -/
def vectorEquiv : ObstructionVector H ≃+ ZMod 2 := by
  classical
  letI := uniqueCoordinate idx
  exact {
    toFun := fun w => w default
    invFun := fun z => Finsupp.single default z
    left_inv := fun w => Finsupp.ext fun j => by rw [Subsingleton.elim j default]; simp
    right_inv := fun z => by simp
    map_add' := fun _ _ => rfl }
end SurfaceConcordance.IndexTwo
