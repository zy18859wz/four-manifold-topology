import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finsupp.Single

/-! Double-coset algebra from §§2–3, for any group and subgroup. -/

namespace SurfaceConcordance

variable {G : Type*} [Group G]

/-- The genuine double-coset space, with no normality requirement. -/
abbrev Label (H : Subgroup G) := DoubleCoset.Quotient (H : Set G) H

abbrev label (H : Subgroup G) (a : G) : Label H := DoubleCoset.mk H H a

/-- Reversing the ordering of a double pair inverts its label representative. -/
def reverseLabel (H : Subgroup G) : Label H → Label H :=
  Quotient.map' (fun g : G => g⁻¹) (by
    intro a b hab
    obtain ⟨x, hx, y, hy, rfl⟩ := DoubleCoset.rel_iff.mp hab
    exact DoubleCoset.rel_iff.mpr
      ⟨y⁻¹, H.inv_mem hy, x⁻¹, H.inv_mem hx, by simp [mul_assoc]⟩)

@[simp] theorem reverseLabel_mk (H : Subgroup G) (a : G) :
    reverseLabel H (label H a) = label H a⁻¹ := rfl

@[simp] theorem reverseLabel_reverseLabel (H : Subgroup G) (D : Label H) :
    reverseLabel H (reverseLabel H D) = D := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep D
  change label H (a⁻¹)⁻¹ = label H a
  rw [inv_inv]

theorem label_change_paths (H : Subgroup G) (a : G) {x y : G}
    (hx : x ∈ H) (hy : y ∈ H) : label H (x * a * y⁻¹) = label H a :=
  (DoubleCoset.eq.mpr ⟨x, hx, y⁻¹, H.inv_mem hy, rfl⟩).symm

theorem label_identity_iff (H : Subgroup G) (a : G) :
    label H a = label H 1 ↔ a ∈ H := by
  rw [eq_comm, DoubleCoset.eq]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    simpa using H.mul_mem hx hy
  · intro ha
    exact ⟨a, ha, 1, H.one_mem, by simp⟩

def SquareRootClosed (H : Subgroup G) : Prop := ∀ g : G, g ^ 2 ∈ H → g ∈ H

/-- If the square of a representative lies in H, inversion preserves its label. -/
theorem selfDual_of_square_mem (H : Subgroup G) (g : G) (hg : g ^ 2 ∈ H) :
    reverseLabel H (label H g) = label H g := by
  apply DoubleCoset.eq.mpr
  exact ⟨1, H.one_mem, g ^ 2, hg, by simp [pow_two]⟩

/-- The condition concerns some representative, and need not hold for every one. -/
theorem selfDual_iff_exists_square_mem (H : Subgroup G) (D : Label H) :
    reverseLabel H D = D ↔ ∃ g : G, label H g = D ∧ g ^ 2 ∈ H := by
  constructor
  · obtain ⟨t, rfl⟩ := Quotient.exists_rep D
    intro h
    change label H t⁻¹ = label H t at h
    obtain ⟨a, ha, b, hb, hrel⟩ := DoubleCoset.eq.mp h.symm
    have ht : t * (a * t) = b⁻¹ := by
      apply (mul_left_inj b).mp
      simp only [inv_mul_cancel]
      calc
        t * (a * t) * b = t * (a * t * b) := mul_assoc _ _ _
        _ = t * t⁻¹ := by rw [← hrel]
        _ = 1 := mul_inv_cancel _
    refine ⟨t * a, (DoubleCoset.eq.mpr ⟨1, H.one_mem, a, ha, by simp⟩).symm, ?_⟩
    have hs : (t * a) ^ 2 = b⁻¹ * a := by
      calc
        (t * a) ^ 2 = (t * (a * t)) * a := by simp only [pow_two, mul_assoc]
        _ = _ := by rw [ht]
    rw [hs]
    exact H.mul_mem (H.inv_mem hb) ha
  · rintro ⟨g, rfl, hg⟩
    exact selfDual_of_square_mem H g hg

abbrev Coordinate (H : Subgroup G) :=
  {D : Label H // reverseLabel H D = D ∧ D ≠ label H 1}

/-- The direct sum of copies of the two-element field indexed by the actual labels. -/
abbrev ObstructionVector (H : Subgroup G) := Coordinate H →₀ ZMod 2

theorem squareRootClosed_iff_noCoordinate (H : Subgroup G) :
    SquareRootClosed H ↔ IsEmpty (Coordinate H) := by
  constructor
  · intro hH
    refine ⟨fun D => ?_⟩
    obtain ⟨g, hg, hs⟩ := (selfDual_iff_exists_square_mem H D.val).mp D.property.1
    exact D.property.2 (hg ▸ (label_identity_iff H g).mpr (hH g hs))
  · intro h g hs
    apply (label_identity_iff H g).mp
    by_contra hne
    exact h.false ⟨label H g, selfDual_of_square_mem H g hs, hne⟩

theorem vector_eq_zero_of_squareRootClosed (H : Subgroup G) (hH : SquareRootClosed H)
    (v : ObstructionVector H) : v = 0 := by
  ext D
  exact ((squareRootClosed_iff_noCoordinate H).mp hH).false D |>.elim

end SurfaceConcordance
