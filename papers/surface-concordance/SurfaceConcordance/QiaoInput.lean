import SurfaceConcordance.QiaoSum
import SurfaceConcordance.StraightenInput

/-! The cancellation implication of Qiao 2.7. This restriction is to
immersions into a single oriented arc of the circle factor. No regularity
condition on the projection away from that arc coordinate is imposed.
The output has only boundary control. -/
noncomputable section
namespace SurfaceConcordance
open Manifold Geometric Raised Qiao Topology
open scoped Manifold ContDiff

def Qiao.bottom {S E : Type*} [TopologicalSpace S] [TopologicalSpace E]
    (L : C(S × I,E)) : C(S,E) :=
  ⟨fun z => L (z,0),L.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- Category B, recent preprint. R. Qiao, arXiv:2603.07785v1,
Definitions 2.2 and 2.5, Theorem 2.7, sufficiency only.
The image subgroup, access path, source paths and sign enter the actual
unsplit sum. There is no collar or interior condition on the *output*. -/
axiom External.qiao_cancellation
    {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
    [PathConnectedSpace (S × I)] [PathConnectedSpace E]
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    {f g : C(S,X)} (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (A : Track f g) (h : C(S × I,ℝ)) (s : Raised.Small h)
    (hb : ∀ᶠ t in 𝓝 (0:I), ∀ z, h (z,t) = 0) (ht : ∀ᶠ t in 𝓝 (1:I), ∀ z, h (z,t) = 0)
    (imm : IsCircleImmersion (circleMap A.map h))
    (transverse : ∀ d : OrderedDouble (circleMap A.map h),
      HeightSigns.frameVolume (doubleMatrix o w A.map h (fromCircle A.map h s d)) ≠ 0)
    (triple : ∀ u v r, circleMap A.map h u = circleMap A.map h v →
      circleMap A.map h u = circleMap A.map h r → u = v ∨ u = r ∨ v = r)
    [Finite (UnorderedDouble (circleMap A.map h))]
    (p : C(E,X × Raised.Circle)) (v : E) (cov : IsCoveringMap (p : E → X × Raised.Circle))
    (L : C(S × I,E)) (proj : ∀ u, p (L u) = (circleMap A.map h u).1)
    (base : S) (ν : Path v (L (base,0)))
    (img : HasWhiskeredImage p v (p.comp (Qiao.bottom L)) base (ν.map p.continuous))
    (zero : Qiao.mu (circleMap A.map h) (circleSign o w A.map h s) p v L proj (base,0) ν = 0) :
    ∃ C, IsCircleEmbedding C ∧ ContinuousMap.HomotopicRel (circleMap A.map h) C (circleEnds S)
end SurfaceConcordance
