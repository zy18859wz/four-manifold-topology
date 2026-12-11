import SurfaceConcordance.InsertRealization
/-! Every track supported in a single interior cell contributes a value
of the based sphere homomorphism, with the initial lift held fixed. -/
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

theorem supported_mem (B : Track f f) (supp : Supported B) :
    continuousQLift B p v hp F hf ef.isEmbedding.injective ef.isEmbedding.injective
      ef.contMDiff ef.contMDiff ∈ (mH o p v).range := by
  obtain ⟨T,t1,t2,t3,t4,t5,t6,t7,c,sc⟩ := External.round_model
  obtain ⟨e,emb,inside,outside⟩ := supp
  obtain ⟨P,β,diff⟩ := disk_difference c sc (f.comp ContinuousMap.fst)
    (ContinuousMap.fst.comp B.map) e emb inside outside
  let γ := PathConnectedSpace.somePath v (F P.x.1)
  let u := moveClass (access P f p F hf v γ)
  obtain ⟨b,hb,int,cls,_,q⟩ := pinch_family P f p hp F hf o v γ sc
    ef.isEmbedding.injective ef.contMDiff (u.symm β)
  have rel : RelEnds B (P.inserted f b hb int) := by
    apply relative_of_projection
    rw [projected]
    exact diff _ _ (cls.trans (u.apply_symm_apply β))
  exact ⟨u.symm β,q.symm.trans (continuousQLift_relEnds _ _ _ _ _ _ _ _ _ _ _ rel).symm⟩

end SurfaceConcordance.Sphere
