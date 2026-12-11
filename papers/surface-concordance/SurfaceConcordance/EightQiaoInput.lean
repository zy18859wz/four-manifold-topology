import SurfaceConcordance.EightQiaoSum

/-! The boundary-relative sufficiency implication in Qiao's Theorem 2.7.
The input sum uses the unsplit double-coset group of the spatial target.
No conclusion about collars, clocks, or relative track homotopies enters it. -/
noncomputable section
namespace SurfaceConcordance
open Geometric Raised Manifold Qiao.Full
open scoped Manifold ContDiff

/-- Category B, recent preprint. R. Qiao, arXiv:2603.07785v1, §2,
Definitions 2.2, 2.5 and Theorem 2.7. Here N is X × (ℝ/ℤ). -/
axiom External.qiao_arbitrary
    {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
    [PathConnectedSpace (S × I)] [PathConnectedSpace E]
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    {f g : C(S,X)} (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (F : Track (flat f) (flat g))
    (imm : IsCircleImmersion F.map)
    (transverse : ∀ r, HeightSigns.frameVolume (frame F o w r) ≠ 0)
    (triple : ∀ u v r, F.map u = F.map v → F.map u = F.map r → u = v ∨ u = r ∨ v = r)
    [Finite (UnorderedDouble F.map)]
    (p : C(E,X × Raised.Circle)) (v : E) (cov : IsCoveringMap (p : E → X × Raised.Circle))
    (L : C(S × I,E)) (proj : ∀ u, p (L u) = (F.map u).1)
    (s : S) (ν : Path v (L (s,0)))
    (img : HasWhiskeredImage p v (p.comp (Qiao.bottom L)) s (ν.map p.continuous))
    (zero : Qiao.mu F.map (Qiao.Full.sign F o w) p v L proj (s,0) ν = 0) :
    ∃ D, IsCircleEmbedding D ∧ ContinuousMap.HomotopicRel F.map D (circleEnds S)
end SurfaceConcordance

namespace SurfaceConcordance.Qiao.Full
open Geometric Raised Filter Topology Manifold Set
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
  [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
  [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
  {f g : C(S,X)} (F : Track (flat f) (flat g))
  (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
  (s : S) {x : X} (b : Path x (f s))
  (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
  (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
  (imm : IsCircleImmersion F.map)
  (tr : ∀ r, HeightSigns.frameVolume (frame F o w r) ≠ 0)
  (triple : ∀ u v r, F.map u = F.map v → F.map u = F.map r → u = v ∨ u = r ∨ v = r)

include ef eg imm tr triple in
theorem to_level [Finite (UnorderedDouble F.map)] (zero : mu F o w s b = 0) :
    ∃ R : C(I × S,X × Raised.Circle),
      ContinuousMap.HomotopicRel F.map (circleLevel R) (circleEnds S) ∧
      IsCircleEmbedding (circleLevel R) := by
  let _ := chart_pathConnected (M:=S × I) (cyl 2)
  let K := coverFor s b
  let P := productProjection K.projection
  let V := (K.point,(0:ℝ))
  let L := lifted F s b
  let ν : Path V (L (s,0)) := PathConnectedSpace.somePath _ _
  have img : HasWhiskeredImage P V (P.comp (Qiao.bottom L)) s (ν.map P.continuous) :=
    whiskered_range P V (Qiao.bottom L) s (lifted_onto F s b) ν
  have vanish := (zero_iff F o w s b ν).mpr zero
  obtain ⟨D,emb,⟨H⟩⟩ := External.qiao_arbitrary o w ef eg F imm tr triple P V
    (productProjection_covering _ K.covering) L (lifted_proj F s b) s ν img vanish
  have fixed (u : S × I) (hu : u ∈ circleEnds S) : D u = F.map u :=
    (H.apply_one u).symm.trans (H.eq_fst 1 hu)
  have lo (z : S) : D (z,0) = ((f z,0),0) :=
    (fixed _ (Or.inl rfl)).trans (F.bottom.self_of_nhds z)
  have hi (z : S) : D (z,1) = ((g z,0),1) :=
    (fixed _ (Or.inr rfl)).trans (F.top.self_of_nhds z)
  obtain ⟨C,eC,rel⟩ := Qiao.normalize D emb lo hi
  obtain ⟨R,rel',eR⟩ := External.bpt_embedded ef eg C eC
  exact ⟨R,ContinuousMap.HomotopicRel.trans ⟨H⟩ (rel.trans rel'),eR⟩

end SurfaceConcordance.Qiao.Full
