import SurfaceConcordance.NineMuGeoMain
import SurfaceConcordance.NineMuAlgRelative
noncomputable section
namespace SurfaceConcordance.Qiao.Full
open Geometric Raised Filter Topology Manifold Set FamilyLocus
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
  [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
  [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
  {f g : C(S,X)} 
attribute [local instance] GraphBuild.Separation.angularAtlas GraphBuild.Separation.angularManifold

variable (F G : Track (flat f) (flat g))
  (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
  (s : S) {x : X} (b : Path x (f s))
  (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
  (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
  (iF : IsCircleImmersion F.map) (iG : IsCircleImmersion G.map)
  (trF : ∀ r, HeightSigns.frameVolume (frame F o w r) ≠ 0)
  (trG : ∀ r, HeightSigns.frameVolume (frame G o w r) ≠ 0)

/-- Full signed self-intersection invariance, allowing any continuous homotopy
relative to the two boundary maps between the transverse immersed endpoints. -/
theorem mu_homotopicRel (rel : ContinuousMap.HomotopicRel F.map G.map (circleEnds S)) :
    letI := finite ef.isEmbedding.injective eg.isEmbedding.injective F iF o w trF
    letI := finite ef.isEmbedding.injective eg.isEmbedding.injective G iG o w trG
    mu F o w s b = mu G o w s b :=
  mu_relEnds F G o w s b ef eg iF iG trF trG (relEnds_of_homotopicRel F G rel)

end SurfaceConcordance.Qiao.Full
