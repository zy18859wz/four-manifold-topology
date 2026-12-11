import SurfaceConcordance.CoverLabels
import SurfaceConcordance.DoubleLocus

/-! The last sentence of Lemma 2.2, on the actual ordered locus. -/
namespace SurfaceConcordance

variable {M E X : Type*} [TopologicalSpace M] [TopologicalSpace E] [TopologicalSpace X]
  [PathConnectedSpace E] [LocallyPathConnectedSpace X] (p : C(E,X)) (v : E) (L : C(M,E))

theorem liftedDoubleLabel_locallyConstant (hp : IsLocalHomeomorph (p : E → X)) :
    IsLocallyConstant (fun z : OrderedDouble (p ∘ L) =>
      fiberPairLabel p v (L z.val.1) (L z.val.2) z.property.2) :=
  fiberPairLabel_locallyConstant_of_localHomeomorph p v hp
    ⟨_, L.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩
    ⟨_, L.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩ _

theorem selfDual_of_ordered_swap (hc : IsCoveringMap (p : E → X))
    {K : Set (OrderedDouble (p ∘ L))} (hK : IsPreconnected K)
    {z : OrderedDouble (p ∘ L)} (hz : z ∈ K) (hs : z.swap ∈ K) :
    reverseLabel _ (fiberPairLabel p v (L z.val.1) (L z.val.2) z.property.2) =
      fiberPairLabel p v (L z.val.1) (L z.val.2) z.property.2 :=
  (fiberPairLabel_swap p v z.property.2).symm.trans
    ((liftedDoubleLabel_locallyConstant p v L hc.isLocalHomeomorph).apply_eq_of_isPreconnected hK hs hz)

end SurfaceConcordance
