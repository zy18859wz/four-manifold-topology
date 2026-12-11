import SurfaceConcordance.CircleCount
import SurfaceConcordance.SphereLabels

/-! For a lift to a quotient covering, the parity calculated from actual crossed
components is supported on double cosets containing an element of order two. -/

noncomputable section
namespace SurfaceConcordance
open CircleCount

variable {M E X G : Type*} [TopologicalSpace M] [TopologicalSpace E] [TopologicalSpace X]
    [Group G] [MulAction G E] {p : E → X}

theorem crossedLabel_contains_order_two (hp : IsQuotientCoveringMap p G) {b : M → E}
    (hb : Continuous b) (H : Subgroup G)
    (c : Crossed (p ∘ b) H (fun z => label H (deckLabel hp b z))) :
    ∃ g : G, label H g = c.val.2.val ∧ orderOf g = 2 := by
  obtain ⟨z, hz⟩ := c.property.2.1.nonempty
  have hd := c.property.2.2 z hz
  obtain ⟨g, hg, ho⟩ := order_two_in_crossed_label hp hb H c.property.2.1.isPreconnected hz
    (swap_mem_orderedOver hz) (fun e => c.val.2.property.2 (hd.symm.trans e))
  exact ⟨g, hg.trans hd, ho⟩

theorem genericVector_vanishes_without_order_two (hp : IsQuotientCoveringMap p G) {b : M → E}
    (hb : Continuous b) (H : Subgroup G)
    [Finite (Crossed (p ∘ b) H (fun z => label H (deckLabel hp b z)))]
    (D : Coordinate H)
    (no_involution : ∀ g : G, label H g = D.val → orderOf g ≠ 2) :
    genericVector (fun z => label H (deckLabel hp b z)) D = 0 := by
  rw [genericVector_apply]
  let : IsEmpty {c : Crossed (p ∘ b) H (fun z => label H (deckLabel hp b z)) // c.val.2 = D} :=
    ⟨fun c => by
      obtain ⟨g, hg, ho⟩ := crossedLabel_contains_order_two hp hb H c.val
      exact no_involution g (hg.trans (congrArg Subtype.val c.property)) ho⟩
  simp

/-- The old-factor part of the sphere contribution. Only the subgroup itself
must be torsion-free, even when the ambient group contains involutions. -/
theorem genericVector_vanishes_in_torsionFree_subgroup
    (hp : IsQuotientCoveringMap p G) {b : M → E}
    (hb : Continuous b) (H P : Subgroup G) (hHP : H ≤ P) [IsMulTorsionFree P]
    [Finite (Crossed (p ∘ b) H (fun z => label H (deckLabel hp b z)))]
    (D : Coordinate H) {a : G} (ha : a ∈ P) (hD : D.val = label H a) :
    genericVector (fun z => label H (deckLabel hp b z)) D = 0 := by
  apply genericVector_vanishes_without_order_two hp hb H D
  intro g hg he
  obtain ⟨x, hx, y, hy, e⟩ := DoubleCoset.eq.mp (hD.symm.trans hg.symm)
  have hmem : g ∈ P := e ▸ P.mul_mem (P.mul_mem (hHP hx) ha) (hHP hy)
  have hle := IsMulTorsionFree.orderOf_le_one (⟨g, hmem⟩ : P)
  rw [Subgroup.orderOf_mk, he] at hle
  exact (by decide : ¬ 2 ≤ 1) hle

end SurfaceConcordance
