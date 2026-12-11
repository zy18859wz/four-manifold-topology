import SurfaceConcordance.OrientedInput
import SurfaceConcordance.GeometricOrdered

/-! A non-self-dual component has two distinct ordering sheets. Prove
compactness and transfer a loop on one actual sheet to a traversal
downstairs. -/
noncomputable section
namespace SurfaceConcordance.OrientedCurve
open Geometric Raised HeightCrossings CircleCount Set Topology

section Cover
variable {M X E : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
    [TopologicalSpace E] [PathConnectedSpace E]
    (p : C(E,X)) (v : E) (A : C(M,X × I)) (L : C(M,E)) (hL : ∀ z, p (L z) = (A z).1)
    (hp : IsCoveringMap (p : E → X)) (K : ConnectedComponents (UnorderedDouble A))
    (mixed : ∀ q ∈ orderedOver K,
      reverseLabel _ (SpatialCount.mapLabel p v A L hL q) ≠ SpatialCount.mapLabel p v A L hL q)

omit [T2Space M] in
theorem closed_component (K : ConnectedComponents (UnorderedDouble A)) :
    IsClosed (componentSet K) := by
  obtain ⟨u,rfl⟩ := ConnectedComponents.surjective_coe K
  rw [component_eq]
  exact isClosed_connectedComponent

include mixed hp in
theorem compact_preimage [CompactSpace M] [T2Space X] : IsCompact (orderedOver K) := by
  refine (compact_ordered_nonidentity p v A L hL hp).of_isClosed_subset
    ((closed_component A K).preimage OrderedDouble.isCoveringMap_forgetOrder.continuous) ?_
  intro q hq
  change SpatialCount.mapLabel p v A L hL q ≠ label _ 1
  intro eq
  apply mixed q hq
  rw [eq,reverseLabel_mk,inv_one]

omit [T2Space M] in
theorem ordered_image (K : ConnectedComponents (UnorderedDouble A)) :
    forgetOrder '' orderedOver K = componentSet K :=
  image_preimage_eq _ (show Function.Surjective (forgetOrder (A := A)) from Quotient.mk_surjective)

theorem component_subset (K : ConnectedComponents (UnorderedDouble A))
    (q : OrderedDouble A) (hq : q ∈ orderedOver K) :
    connectedComponent q ⊆ orderedOver K := by
  change ConnectedComponents.mk (forgetOrder q) = K at hq
  rw [← hq, orderedOver, component_eq]
  exact OrderedDouble.isCoveringMap_forgetOrder.continuous.mapsTo_connectedComponent q

include mixed hp in
theorem projected_traversal [LocallyPathConnectedSpace X]
    (r : C(I,OrderedDouble A)) (hr : Traversal K r)
    (l : C(I,OrderedDouble A)) (first : l 0 = r 0) (last : l 1 = r 0)
    (inj : InjOn l (Iio 1)) (ran : l '' (Iio 1) = connectedComponent (r 0)) :
    Traversal K l := by
  let d := SpatialCount.mapLabel p v A L hL
  have lc := SpatialCount.locallyConstant p v A L hL hp
  have sw (q : OrderedDouble A) : d q.swap = reverseLabel _ (d q) :=
    fiberPairLabel_swap p v (SpatialCount.spatialEq p A L hL q)
  have over (t : I) : l t ∈ orderedOver K := by
    apply component_subset A K (r 0) (hr.over 0)
    rw [← first]
    exact l.continuous.mapsTo_connectedComponent 0
      (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _)
  refine ⟨over,congrArg forgetOrder (last.trans first.symm),?_,?_,?_⟩
  · intro t ht u hu eq
    rcases (forgetOrder_eq_iff (l t) (l u)).mp eq with e|e
    · exact inj ht hu e
    · refine (mixed _ (over t) ?_).elim
      exact (sw _).symm.trans ((congrArg d e).trans
        ((lc.comp_continuous l.continuous).apply_eq_of_preconnectedSpace u t))
  · intro z hz
    obtain ⟨u,_,eq⟩ := hr.onto z hz
    have hu : r u ∈ connectedComponent (r 0) :=
      r.continuous.mapsTo_connectedComponent 0
        (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _)
    rw [← ran] at hu
    obtain ⟨t,ht,he⟩ := hu
    exact ⟨t,ht,(congrArg forgetOrder he).trans eq⟩
  · have ret := return_same_label A K d sw lc mixed r hr
    exact iff_of_false (fun hc => hr.monodromy.mp hc ret)
      (fun h => h (last.trans first.symm))
end Cover
end SurfaceConcordance.OrientedCurve
