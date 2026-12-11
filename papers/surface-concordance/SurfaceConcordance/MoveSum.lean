import SurfaceConcordance.MoveReindex
import SurfaceConcordance.MoveComponent
import SurfaceConcordance.ToggleCount

/-! Compute the entire generic obstruction from a disjoint finite
parametrization of the ordered locus by crossed circles. -/
noncomputable section
namespace SurfaceConcordance.Toggle
open CircleCount
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {M Q G : Type*} [TopologicalSpace M] [T2Space M] [Group G] {A : M → Q} {H : Subgroup G}

/-- Finite parity formula, including the empty family. The hypothesis on
the label is pointwise on the given parametrization. No injectivity of
the coordinate family is needed for the sum. -/
theorem vector_eq (L : Finset ℕ+) (D : ℕ+ → Coordinate H)
    (d : OrderedDouble A → Label H) [Finite (Crossed A H d)]
    (e : ↥L → UnitAddCircle → OrderedDouble A) (ce : ∀ i, Continuous (e i))
    (inj : ∀ i, Function.Injective (e i))
    (sw : ∀ i θ, e i (θ + Band.half) = (e i θ).swap)
    (sep : ∀ i j x y, e i x = e j y → i = j)
    (cover : ∀ z, ∃ i x, e i x = z)
    (labels : ∀ n θ, d (e n θ) = (D n.val).val) :
    genericVector d = ∑ n ∈ L, Finsupp.single (D n) 1 := by
  apply reindex_vector L D d (allEquiv e ce inj sw sep cover)
  intro n z hz
  rw [all_ordered] at hz
  obtain ⟨θ,rfl⟩ := hz
  exact labels n θ

end SurfaceConcordance.Toggle
