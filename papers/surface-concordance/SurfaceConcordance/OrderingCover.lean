import SurfaceConcordance.DoubleLocus
import Mathlib.Topology.Covering.Quotient
import Mathlib.Data.ZMod.Basic

namespace SurfaceConcordance.OrderedDouble
variable {M Q : Type*} {A : M → Q}

private theorem bit_cases : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide

private def act (i : ZMod 2) (z : OrderedDouble A) := if i = 0 then z else z.swap

instance : AddAction (ZMod 2) (OrderedDouble A) where
  vadd := act
  zero_vadd _ := rfl
  add_vadd i j x := by
    change act (i+j) x = act i (act j x)
    rcases bit_cases i with rfl | rfl <;> rcases bit_cases j with rfl | rfl <;>
      simp [act, show (1 + 1 : ZMod 2) = 0 by decide]

private theorem one_vadd (z : OrderedDouble A) : (1 : ZMod 2) +ᵥ z = z.swap := by
  rfl

theorem continuous_swap [TopologicalSpace M] : Continuous (swap (A := A)) :=
  (_root_.continuous_swap.comp continuous_subtype_val).subtype_mk _

/-- The actual ordering projection is a covering, also away from any
genericity or immersivity assumptions on A. Hausdorff separation in the
domain supplies disjoint neighbourhoods of the two distinct preimages. -/
theorem orderingQuotientCover [TopologicalSpace M] [T2Space M] :
    IsAddQuotientCoveringMap (forgetOrder (A := A)) (ZMod 2) where
  toIsQuotientMap := isQuotientMap_quot_mk
  continuous_const_vadd i := by
    rcases bit_cases i with rfl | rfl
    · exact continuous_id
    · simpa only [one_vadd] using (continuous_swap (A := A))
  apply_eq_iff_mem_orbit := by
    intro p q
    rw [forgetOrder_eq_iff]
    constructor
    · rintro (rfl | h)
      · exact ⟨0, rfl⟩
      · exact ⟨1, by change q.swap = p; rw [← h, swap_swap]⟩
    · rintro ⟨i,hi⟩
      rcases bit_cases i with rfl | rfl
      · exact Or.inl (by simpa only [zero_vadd] using hi.symm)
      · change q.swap = p at hi
        exact Or.inr (by rw [← hi,swap_swap])
  disjoint p := by
    obtain ⟨U,V,hoU,hoV,hU,hV,hd⟩ := t2_separation p.property.1
    let O := {z : OrderedDouble A | z.val.1 ∈ U ∧ z.val.2 ∈ V}
    have ho : IsOpen O := (hoU.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (hoV.preimage (continuous_snd.comp continuous_subtype_val))
    refine ⟨O, ho.mem_nhds ⟨hU,hV⟩, ?_⟩
    intro i hi
    rcases bit_cases i with hi' | rfl
    · exact hi'
    · obtain ⟨_,⟨q,hq,rfl⟩,hq'⟩ := hi
      change q.swap ∈ O at hq'
      exact (Set.disjoint_left.mp hd hq'.1 hq.2).elim

theorem isCoveringMap_forgetOrder [TopologicalSpace M] [T2Space M] :
    IsCoveringMap (forgetOrder (A := A)) := orderingQuotientCover.isCoveringMap

end SurfaceConcordance.OrderedDouble
