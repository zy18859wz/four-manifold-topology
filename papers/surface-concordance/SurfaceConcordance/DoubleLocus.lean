import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-! Ordered and unordered double pairs of an actual map. A connected family
containing a pair and its reverse obstructs separating the map by a real height. -/

namespace SurfaceConcordance
variable {M Q : Type*}

/-- The subspace of the deleted square cut out by equality of images. -/
def OrderedDouble (A : M → Q) := {p : M × M // p.1 ≠ p.2 ∧ A p.1 = A p.2}

namespace OrderedDouble
variable {A : M → Q}

def swap (p : OrderedDouble A) : OrderedDouble A :=
  ⟨p.val.swap, p.property.1.symm, p.property.2.symm⟩

@[simp] theorem swap_swap (p : OrderedDouble A) : swap (swap p) = p := rfl

theorem swap_ne (p : OrderedDouble A) : swap p ≠ p :=
  fun e => p.property.1 ((congrArg (fun q : OrderedDouble A => q.val.1) e).symm)

def unorderedRel (A : M → Q) : Setoid (OrderedDouble A) where
  r p q := p = q ∨ swap p = q
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro p q (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (by rw [← h, swap_swap])
    trans := by
      rintro p q v (rfl | rfl) h
      · exact h
      · rcases h with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl }

end OrderedDouble

def UnorderedDouble (A : M → Q) := Quotient (OrderedDouble.unorderedRel A)

def forgetOrder {A : M → Q} (p : OrderedDouble A) : UnorderedDouble A :=
  Quotient.mk _ p

theorem forgetOrder_eq_iff {A : M → Q} (p q : OrderedDouble A) :
    forgetOrder p = forgetOrder q ↔ p = q ∨ p.swap = q := Quotient.eq

noncomputable instance [TopologicalSpace M] (A : M → Q) : TopologicalSpace (OrderedDouble A) :=
  inferInstanceAs (TopologicalSpace {p : M × M // p.1 ≠ p.2 ∧ A p.1 = A p.2})

instance [TopologicalSpace M] (A : M → Q) : TopologicalSpace (UnorderedDouble A) :=
  inferInstanceAs (TopologicalSpace (Quotient (OrderedDouble.unorderedRel A)))

theorem height_collision_of_swap_mem [TopologicalSpace M] {A : M → Q}
    (h : M → ℝ) (hh : Continuous h) {K : Set (OrderedDouble A)} (hK : IsPreconnected K)
    {p : OrderedDouble A} (hp : p ∈ K) (hs : p.swap ∈ K) :
    ∃ q ∈ K, h q.val.1 = h q.val.2 := by
  have h₁ : Continuous (fun q : OrderedDouble A => h q.val.1) :=
    hh.comp (continuous_fst.comp continuous_subtype_val)
  have h₂ : Continuous (fun q : OrderedDouble A => h q.val.2) :=
    hh.comp (continuous_snd.comp continuous_subtype_val)
  rcases le_total (h p.val.1) (h p.val.2) with hj | hj
  · exact hK.intermediate_value₂ hp hs h₁.continuousOn h₂.continuousOn hj hj
  · exact hK.intermediate_value₂ hs hp h₁.continuousOn h₂.continuousOn hj hj

theorem height_not_injective_of_swap_mem [TopologicalSpace M] {A : M → Q}
    (h : M → ℝ) (hh : Continuous h) {K : Set (OrderedDouble A)} (hK : IsPreconnected K)
    {p : OrderedDouble A} (hp : p ∈ K) (hs : p.swap ∈ K) :
    ¬ Function.Injective (fun x => (A x, h x)) := by
  obtain ⟨q, _, he⟩ := height_collision_of_swap_mem h hh hK hp hs
  exact fun hinj => q.property.1 (hinj (Prod.ext q.property.2 he))

end SurfaceConcordance
