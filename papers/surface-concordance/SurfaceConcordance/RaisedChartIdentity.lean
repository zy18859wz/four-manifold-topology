import SurfaceConcordance.RaisedCircleSum
import SurfaceConcordance.RaisedIdentity

/-! The additional circle coordinate and the full product-path definition,
with the inverse function theorem and compactness supplying isolation and
finiteness from the actual differential and immersion conditions. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Set Topology Raised CircleCount
open scoped Manifold ContDiff
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] [PathConnectedSpace E]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [CompactSpace S] [T2Space S] [T2Space X] {f g : C(S,X)}
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    (A : Track f g) (p : C(E,X)) (v : E) (hp : IsCoveringMap (p : E → X))
    (F : C(S,E)) (hf : (p : E → X) ∘ F = f) (fi : Function.Injective f)
    (gi : Function.Injective g) (reg : Generic A) (h : C(S × I,ℝ)) (s : Raised.Small h)

/-- The extra real coordinate is placed before the time coordinate. -/
abbrev raisedTrackModel := ((𝓡 4).prod 𝓘(ℝ,ℝ)).prod (𝓡∂ 1)

theorem height_identity_in_charts
    (imm : Manifold.IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h))
    (transverse : ∀ q, HeightSigns.frameVolume (doubleMatrix o w A.map h q) ≠ 0)
    (smooth : ∀ q, delta A.map h q = 0 →
      ContDiffAt ℝ 1 (differenceAt o w A.map h q) (pairCoordinates o A.map q q))
    (invertible : ∀ q, delta A.map h q = 0 → ∃ e : PairCoord ≃L[ℝ] (Fin 6 → ℝ),
      HasFDerivAt (differenceAt o w A.map h q) (e : PairCoord →L[ℝ] (Fin 6 → ℝ))
        (pairCoordinates o A.map q q))
    (adapt : ∀ K : ConnectedComponents (UnorderedDouble A.map),
      (∃ u : UnorderedDouble (Raised.map A.map h), (unordered A.map h u).val ∈ componentSet K) →
      (∀ q ∈ orderedOver K,
        let D := SpatialCount.mapLabel p v A.map (A.liftFrom p hp F hf) (A.liftFrom_projects p hp F hf) q
        reverseLabel _ D ≠ D) →
      AdaptedCircuit o w A.map h K) :
    ∃ fin : Finite (UnorderedDouble (Raised.map A.map h)),
      letI := fin
      circleSignedSum o w A.map h s p v (A.liftFrom p hp F hf) (A.liftFrom_projects p hp F hf) =
        SignedTarget.iota _ (qLift A p v hp F hf fi gi reg) := by
  have simple (q) (hz : delta A.map h q = 0) : ∃ U ∈ 𝓝 q, InjOn (delta A.map h) U := by
    obtain ⟨e,he⟩ := invertible q hz
    exact delta_injOn_of_invertible o w A.map h q (smooth q hz) e he
  letI := simple_finite A.map h s (immersion_locally_injective imm) simple
  refine ⟨inferInstance,?_⟩
  rw [circleSignedSum_eq]
  exact height_identity_of_adapted o w A p v hp F hf fi gi reg h s transverse simple adapt
end SurfaceConcordance.Geometric
