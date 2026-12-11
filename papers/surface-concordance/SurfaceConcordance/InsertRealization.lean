import SurfaceConcordance.InsertSum
import SurfaceConcordance.InsertDisk
/-! Every value of the based sphere homomorphism occurs on an actual
track whose lift has the specified two ends. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {S X E : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [TopologicalSpace X] [TopologicalSpace E]
    [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [ConnectedSpace S] [PathConnectedSpace E] [ConnectedSpace X]
    (o : OrientedAtlas 4 X) (p : C(E,X)) (v : E) (hp : IsCoveringMap (p : E → X))
    {f : C(S,X)} (F : C(S,E)) (hf : (p : E → X) ∘ F = f)
    (ef : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)

theorem realize (a : PiThree X (p v)) :
    ∃ B : Track f f, B.terminalLift p hp F hf = F ∧
      continuousQLift B p v hp F hf ef.isEmbedding.injective ef.isEmbedding.injective
        ef.contMDiff ef.contMDiff = mH o p v a := by
  obtain ⟨T,t1,t2,t3,t4,t5,t6,t7,c,sc⟩ := External.round_model
  let x : S × I := (Classical.arbitrary S,Concat.mid)
  have ht : 0 < x.2 ∧ x.2 < 1 := by
    change (0:ℝ) < 1 / 2 ∧ (1:ℝ) / 2 < 1
    norm_num
  obtain ⟨P,_⟩ := exists_pinch c sc x ht
  obtain ⟨b,hb,int,_,ter,q⟩ := pinch_family P f p hp F hf o v
    (PathConnectedSpace.somePath _ _) sc ef.isEmbedding.injective ef.contMDiff a
  exact ⟨P.inserted f b hb int,ter,q⟩

end SurfaceConcordance.Sphere
