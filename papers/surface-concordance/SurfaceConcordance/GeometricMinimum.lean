import SurfaceConcordance.CircleCount
import Mathlib.SetTheory.Cardinal.Finite

/-! The lower bound on a single map, with all sheet-exchanging circles in the
counting target. No marking or finiteness condition is placed on this target
in the injection theorem. -/
noncomputable section
namespace SurfaceConcordance.CircleCount

variable {M Q G : Type*} [TopologicalSpace M] [Group G] {H : Subgroup G} {A : M → Q}

/-- All crossed circle components, including ones with the identity label. -/
def AllCrossed (A : M → Q) :=
  {k : ConnectedComponents (UnorderedDouble A) //
    Nonempty (componentSet k ≃ₜ AddCircle (1 : ℝ)) ∧ IsConnected (orderedOver k)}

def toAllCrossed {d : OrderedDouble A → Label H} (c : Crossed A H d) : AllCrossed A :=
  ⟨c.val.1, c.property.1, c.property.2.1⟩

theorem toAllCrossed_injective (d : OrderedDouble A → Label H) :
    Function.Injective (toAllCrossed (d := d)) := fun _ _ h =>
  component_injective (congrArg Subtype.val h)

/-- An injection of any finite collection of different nonzero coordinates
into the actual set of all crossed circle components of this map. -/
theorem nonzero_coordinates_embed (d : OrderedDouble A → Label H) [Finite (Crossed A H d)]
    (s : Finset (Coordinate H)) (hn : ∀ D ∈ s, genericVector d D ≠ 0) :
    Nonempty (s ↪ AllCrossed A) := by
  classical
  have realized (D : s) : Nonempty {c : Crossed A H d // c.val.2 = D.val} := by
    by_contra! empty
    haveI := empty
    exact hn D.val D.property (by rw [genericVector_apply]; simp)
  let c (D : s) := Classical.choice (realized D)
  refine ⟨⟨fun D => toAllCrossed (c D).val, ?_⟩⟩
  intro D F he
  have h := toAllCrossed_injective d he
  apply Subtype.ext
  exact (c D).property.symm.trans
    ((congrArg (fun k : Crossed A H d => k.val.2) h).trans (c F).property)

/-- The total count as an extended natural accommodates a possibly infinite
identity-labelled locus. It agrees with ordinary counting on finite sets. -/
theorem card_coordinates_le_total (d : OrderedDouble A → Label H) [Finite (Crossed A H d)]
    (s : Finset (Coordinate H)) (hn : ∀ D ∈ s, genericVector d D ≠ 0) :
    (s.card : ℕ∞) ≤ ENat.card (AllCrossed A) := by
  obtain ⟨f⟩ := nonzero_coordinates_embed d s hn
  simpa using ENat.card_le_card_of_injective f.injective

/-- The geometric counting inequality for finite total count. -/
theorem card_coordinates_le_allCrossed (d : OrderedDouble A → Label H) [Finite (Crossed A H d)]
    [Finite (AllCrossed A)] (s : Finset (Coordinate H)) (hn : ∀ D ∈ s, genericVector d D ≠ 0) :
    s.card ≤ Nat.card (AllCrossed A) := by
  obtain ⟨f⟩ := nonzero_coordinates_embed d s hn
  simpa using Nat.card_le_card_of_injective f f.injective

end SurfaceConcordance.CircleCount
