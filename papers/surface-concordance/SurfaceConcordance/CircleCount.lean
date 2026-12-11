import SurfaceConcordance.DoubleLocus
import SurfaceConcordance.Labels
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Connected.Clopen

/-! Count actual circle components of the unordered double locus, using the
connectedness of the full inverse image under the ordering projection.
Finiteness is an explicit domain condition. -/
noncomputable section
namespace SurfaceConcordance
variable {M Q G : Type*} [TopologicalSpace M] [Group G] {H : Subgroup G} {A : M → Q}

namespace CircleCount
def componentSet (k : ConnectedComponents (UnorderedDouble A)) : Set (UnorderedDouble A) :=
  {u | ConnectedComponents.mk u = k}

def orderedOver (k : ConnectedComponents (UnorderedDouble A)) : Set (OrderedDouble A) :=
  forgetOrder ⁻¹' componentSet k

theorem swap_mem_orderedOver {k : ConnectedComponents (UnorderedDouble A)} {p : OrderedDouble A}
    (hp : p ∈ orderedOver k) : p.swap ∈ orderedOver k := by
  have he : forgetOrder p = forgetOrder p.swap := (forgetOrder_eq_iff _ _).mpr (Or.inr rfl)
  change forgetOrder p.swap ∈ componentSet k
  rw [← he]
  exact hp

/-- One counted object is an actual component, its label, and the properties
in Definition 2.4. The topology on the sets is the subtype topology. -/
def Crossed (A : M → Q) (H : Subgroup G) (d : OrderedDouble A → Label H) :=
  {v : ConnectedComponents (UnorderedDouble A) × Coordinate H //
    Nonempty (componentSet v.1 ≃ₜ AddCircle (1 : ℝ)) ∧
    IsConnected (orderedOver v.1) ∧ ∀ p ∈ orderedOver v.1, d p = v.2.val}

theorem component_injective {d : OrderedDouble A → Label H} :
    Function.Injective (fun v : Crossed A H d => v.val.1) := by
  intro a b he
  obtain ⟨p,hp⟩ := a.property.2.1.nonempty
  change a.val.1 = b.val.1 at he
  have hb : p ∈ orderedOver b.val.1 := by rwa [← he]
  apply Subtype.ext
  exact Prod.ext he (Subtype.ext ((a.property.2.2 p hp).symm.trans (b.property.2.2 p hb)))

/-- Finite-support parity vector before proving invariance under generic
approximation. No choice of enumeration of the components enters. -/
def genericVector (d : OrderedDouble A → Label H) [Finite (Crossed A H d)] : ObstructionVector H := by
  classical
  letI := Fintype.ofFinite (Crossed A H d)
  exact ∑ k : Crossed A H d, Finsupp.single k.val.2 1

theorem genericVector_apply (d : OrderedDouble A → Label H) [Finite (Crossed A H d)]
    (c : Coordinate H) : genericVector d c =
      (Nat.card {k : Crossed A H d // k.val.2 = c} : ZMod 2) := by
  classical
  letI := Fintype.ofFinite (Crossed A H d)
  simp [genericVector, Finset.sum_apply', Finsupp.single_apply, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- If the actual projected map lifts to an injective map by adding a
continuous real coordinate, there are no crossed components to count. -/
theorem isEmpty_crossed_of_height {d : OrderedDouble A → Label H} (h : M → ℝ)
    (hh : Continuous h) (hi : Function.Injective fun x => (A x, h x)) :
    IsEmpty (Crossed A H d) := by
  constructor
  intro k
  obtain ⟨p,hp⟩ := k.property.2.1.nonempty
  exact height_not_injective_of_swap_mem h hh k.property.2.1.isPreconnected hp
    (swap_mem_orderedOver hp) hi

theorem genericVector_eq_zero_of_height (d : OrderedDouble A → Label H)
    [Finite (Crossed A H d)] (h : M → ℝ) (hh : Continuous h)
    (hi : Function.Injective fun x => (A x, h x)) : genericVector d = 0 := by
  haveI := isEmpty_crossed_of_height (d := d) h hh hi
  classical
  simp [genericVector]

end CircleCount
end SurfaceConcordance
