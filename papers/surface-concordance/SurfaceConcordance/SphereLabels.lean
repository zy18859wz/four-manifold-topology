import Mathlib.Topology.Covering.Quotient
import Mathlib.GroupTheory.OrderOfElement
import SurfaceConcordance.Labels
import SurfaceConcordance.DoubleLocus

/-! The order-two argument in section 6.1 for an actual map that lifts to a
quotient covering. For the sphere application the covering is universal and
a based lift exists. Neither a construction of that universal covering nor
a genericity theorem is required for the statement below. -/

namespace SurfaceConcordance

variable {M E X G : Type*} [TopologicalSpace M] [TopologicalSpace E] [TopologicalSpace X]
  [Group G] [MulAction G E] {p : E → X}

/-- Unique deck-group element carrying the second lifted point to the first. -/
noncomputable def deckLabel (hp : IsQuotientCoveringMap p G) (b : M → E)
    (z : OrderedDouble (p ∘ b)) : G :=
  Classical.choose (hp.apply_eq_iff_mem_orbit.mp z.property.2)

omit [TopologicalSpace M] in
theorem deckLabel_smul (hp : IsQuotientCoveringMap p G) (b : M → E)
    (z : OrderedDouble (p ∘ b)) : deckLabel hp b z • b z.val.2 = b z.val.1 :=
  Classical.choose_spec (hp.apply_eq_iff_mem_orbit.mp z.property.2)

/-- The element is constant along a preconnected subset of the ordered double locus. -/
theorem deckLabel_constOn (hp : IsQuotientCoveringMap p G) {b : M → E} (hb : Continuous b)
    {K : Set (OrderedDouble (p ∘ b))} (hK : IsPreconnected K)
    {z w : OrderedDouble (p ∘ b)} (hz : z ∈ K) (hw : w ∈ K) :
    deckLabel hp b z = deckLabel hp b w := by
  let := hp.toContinuousConstSMul
  let k := deckLabel hp b z
  let left (q : OrderedDouble (p ∘ b)) := k • b q.val.2
  let right (q : OrderedDouble (p ∘ b)) := b q.val.1
  have hl : Continuous left :=
    (hb.comp (continuous_snd.comp continuous_subtype_val)).const_smul k
  have hr : Continuous right := hb.comp (continuous_fst.comp continuous_subtype_val)
  have hproj : K.EqOn (p ∘ left) (p ∘ right) := by
    intro q _
    exact (hp.map_smul k).trans q.property.2.symm
  have he := hp.isCoveringMap.eqOn_of_comp_eqOn hK hl.continuousOn hr.continuousOn hproj hz
    (deckLabel_smul hp b z)
  let := hp.isCancelSMul
  exact IsCancelSMul.right_cancel _ _ (b w.val.2)
    ((he hw).trans (deckLabel_smul hp b w).symm)

omit [TopologicalSpace M] in
/-- Reversing the ordering inverts the genuine group-valued label. -/
theorem deckLabel_swap (hp : IsQuotientCoveringMap p G) (b : M → E)
    (z : OrderedDouble (p ∘ b)) : deckLabel hp b z.swap = (deckLabel hp b z)⁻¹ := by
  let := hp.isCancelSMul
  apply IsCancelSMul.right_cancel _ _ (b z.val.1)
  calc
    deckLabel hp b z.swap • b z.val.1 = b z.val.2 := deckLabel_smul hp b z.swap
    _ = (deckLabel hp b z)⁻¹ • b z.val.1 := by
      conv_rhs => rw [← deckLabel_smul hp b z, inv_smul_smul]

/-- At a sheet-exchanging ordered family, any nonidentity double coset of
the group-valued label contains an element of order exactly two. -/
theorem order_two_in_crossed_label (hp : IsQuotientCoveringMap p G) {b : M → E}
    (hb : Continuous b) (H : Subgroup G) {K : Set (OrderedDouble (p ∘ b))}
    (hK : IsPreconnected K) {z : OrderedDouble (p ∘ b)} (hz : z ∈ K) (hs : z.swap ∈ K)
    (hne : label H (deckLabel hp b z) ≠ label H 1) :
    ∃ g : G, label H g = label H (deckLabel hp b z) ∧ orderOf g = 2 := by
  let k := deckLabel hp b z
  have h : k = k⁻¹ := (deckLabel_constOn hp hb hK hz hs).trans (deckLabel_swap hp b z)
  refine ⟨k, rfl, orderOf_eq_prime ?_ ?_⟩
  · calc
      k ^ 2 = k * k := pow_two k
      _ = k * k⁻¹ := congrArg (k * ·) h
      _ = 1 := mul_inv_cancel k
  · intro e
    exact hne (congrArg (label H) e)

end SurfaceConcordance
