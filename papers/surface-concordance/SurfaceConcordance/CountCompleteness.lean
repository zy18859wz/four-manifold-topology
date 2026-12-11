import SurfaceConcordance.CrossedLabel
import SurfaceConcordance.LiftedCount

/-! Characterize exactly which actual components are enumerated by the parity count. -/
namespace SurfaceConcordance.LiftedCount

open CircleCount

variable {P E X : Type*} [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace X]
  [PathConnectedSpace E] [LocallyPathConnectedSpace X] (p : C(E,X)) (v : E) (L : C(P,E))

theorem counted_iff (hc : IsCoveringMap (p : E → X))
    (k : ConnectedComponents (UnorderedDouble (p ∘ L))) :
    (∃! c : Crossed (p ∘ L) (pointedSubgroup p v) (mapLabel p v L), c.val.1 = k) ↔
    Nonempty (componentSet k ≃ₜ AddCircle (1 : ℝ)) ∧ IsConnected (orderedOver k) ∧
      ∃ z ∈ orderedOver k, L z.val.1 ≠ L z.val.2 := by
  constructor
  · rintro ⟨c,rfl,_⟩
    obtain ⟨z,hz⟩ := c.property.2.1.nonempty
    refine ⟨c.property.1,c.property.2.1,z,hz,fun e => ?_⟩
    exact c.val.2.property.2 ((c.property.2.2 z hz).symm.trans
      ((fiberPairLabel_identity_iff p v hc z.property.2).mpr e))
  · rintro ⟨circle,conn,z,hz,hne⟩
    let D : Coordinate (pointedSubgroup p v) := ⟨mapLabel p v L z,
      selfDual_of_ordered_swap p v L hc conn.isPreconnected hz (swap_mem_orderedOver hz),
      fun h => hne ((fiberPairLabel_identity_iff p v hc z.property.2).mp h)⟩
    let c : Crossed (p ∘ L) (pointedSubgroup p v) (mapLabel p v L) :=
      ⟨(k,D),circle,conn,fun _ hw =>
        (liftedDoubleLabel_locallyConstant p v L hc.isLocalHomeomorph).apply_eq_of_isPreconnected
          conn.isPreconnected hw hz⟩
    exact ⟨c,rfl,fun _ h => component_injective h⟩

end SurfaceConcordance.LiftedCount
