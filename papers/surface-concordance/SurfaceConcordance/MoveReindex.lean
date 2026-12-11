import SurfaceConcordance.MoveConsequences

/-! Transport the actual circle parity sum along a parametrization of the
full set of crossed components. Repeated coordinates are permitted. -/
noncomputable section
namespace SurfaceConcordance.Toggle
open CircleCount
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {M Q G : Type*} [TopologicalSpace M] [Group G] {A : M → Q} {H : Subgroup G}

theorem reindex_vector (L : Finset ℕ+) (D : ℕ+ → Coordinate H)
    (d : OrderedDouble A → Label H) [Finite (Crossed A H d)]
    (k : ↥L ≃ AllCrossed A)
    (labels : ∀ n, ∀ z ∈ orderedOver (k n).val, d z = (D n.val).val) :
    genericVector d = ∑ n ∈ L, Finsupp.single (D n) 1 := by
  let c (n : ↥L) : Crossed A H d :=
    ⟨((k n).val,D n.val),(k n).property.1,(k n).property.2,labels n⟩
  have bij : Function.Bijective c := by
    constructor
    · intro n m e
      exact k.injective (Subtype.ext (congrArg (fun z : Crossed A H d => z.val.1) e))
    intro z
    obtain ⟨n,eq⟩ := k.surjective (toAllCrossed z)
    exact ⟨n,component_injective (congrArg Subtype.val eq)⟩
  letI := Fintype.ofFinite (Crossed A H d)
  let F : ℕ+ → ObstructionVector H := fun n => Finsupp.single (D n) 1
  calc
    genericVector d = ∑ n : ↥L, F n.val := by
      symm
      exact Fintype.sum_equiv (Equiv.ofBijective c bij) _ _ (fun n => rfl)
    _ = _ := Finset.sum_attach L F

end SurfaceConcordance.Toggle
