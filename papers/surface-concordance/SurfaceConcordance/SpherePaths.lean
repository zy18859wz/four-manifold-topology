import SurfaceConcordance.CoverLabels
import SurfaceConcordance.DoubleLocus
import Mathlib.GroupTheory.OrderOfElement

/-! A second formulation of the order-two argument in the ambient fundamental
group itself, using based paths in a simply connected source. -/

namespace SurfaceConcordance

noncomputable section

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] [SimplyConnectedSpace M]
    (A : C(M,X)) (v : M)

def basedPairElement (z : OrderedDouble A) : FundamentalGroup X (A v) :=
  loopFromPaths (FundamentalGroupoid.map A)
    (FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath v z.val.1⟧)
    (FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath v z.val.2⟧)
    (congrArg FundamentalGroupoid.mk z.property.2)

private theorem sourceLabel_injective :
    Function.Injective (label (pointedSubgroup A v)) := by
  intro g h e
  obtain ⟨x, ⟨a, rfl⟩, y, ⟨b, rfl⟩, he⟩ := DoubleCoset.eq.mp e
  rw [Subsingleton.elim a 1, Subsingleton.elim b 1, map_one, one_mul, mul_one] at he
  exact he.symm

theorem basedPairElement_self_inverse (z : OrderedDouble A)
    (hj : Joined z z.swap) : basedPairElement A v z = (basedPairElement A v z)⁻¹ := by
  let f : C(OrderedDouble A, M) := ⟨fun q => q.val.1, continuous_fst.comp continuous_subtype_val⟩
  let g : C(OrderedDouble A, M) := ⟨fun q => q.val.2, continuous_snd.comp continuous_subtype_val⟩
  have step := fiberPairLabel_eq_of_joined A v f g (fun q => q.property.2) hj
  have swap := fiberPairLabel_swap A v z.property.2
  apply sourceLabel_injective A v
  exact step.symm.trans swap

/-- In the fundamental group based at the image of the marked point, the path
label itself has order two whenever there is a path of ordered double pairs
to its reverse and the associated H-double coset is nonidentity. -/
theorem basedPairElement_order_two (H : Subgroup (FundamentalGroup X (A v)))
    (z : OrderedDouble A) (hj : Joined z z.swap)
    (hne : label H (basedPairElement A v z) ≠ label H 1) :
    orderOf (basedPairElement A v z) = 2 := by
  let k := basedPairElement A v z
  have h : k = k⁻¹ := basedPairElement_self_inverse A v z hj
  apply orderOf_eq_prime
  · calc
      k ^ 2 = k * k := pow_two k
      _ = k * k⁻¹ := congrArg (k * ·) h
      _ = 1 := mul_inv_cancel k
  · exact fun e => hne (congrArg (label H) e)

end
end SurfaceConcordance
