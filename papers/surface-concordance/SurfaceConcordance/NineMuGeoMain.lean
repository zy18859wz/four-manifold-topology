import SurfaceConcordance.NineMuGeoCompare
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
  {f g : C(S,X)} (T : I → Track (flat f) (flat g))
attribute [local instance] GraphBuild.Separation.angularAtlas GraphBuild.Separation.angularManifold

variable (F G : Track (flat f) (flat g))
  (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
  (s : S) {x : X} (b : Path x (f s))
  (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
  (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
  (iF : IsCircleImmersion F.map) (iG : IsCircleImmersion G.map)
  (trF : ∀ r, HeightSigns.frameVolume (frame F o w r) ≠ 0)
  (trG : ∀ r, HeightSigns.frameVolume (frame G o w r) ≠ 0)

/-- Definition 3.1, paragraph on invariance. The parameter homotopy is merely
continuous and its separate tracks need not have a common collar, lift, immersion
or transversality. The full signed target retains every integral angular winding. -/
theorem mu_relEnds (rel : RelEnds F G) :
    letI := finite ef.isEmbedding.injective eg.isEmbedding.injective F iF o w trF
    letI := finite ef.isEmbedding.injective eg.isEmbedding.injective G iG o w trG
    mu F o w s b = mu G o w s b := by
  let fi := ef.isEmbedding.injective
  let gi := eg.isEmbedding.injective
  letI := finite fi gi F iF o w trF
  letI := finite fi gi G iG o w trG
  obtain ⟨T,c,start,finish⟩ := rel
  obtain ⟨A,ac,a₀,a₁,r₀,r₁,t₀,t₁⟩ := Track.uniformize T c
  obtain ⟨R₀,d₀,o₀,m₀⟩ := mem_nhds_iff.mp r₀
  obtain ⟨R₁,d₁,o₁,m₁⟩ := mem_nhds_iff.mp r₁
  obtain ⟨B₀,b₀,p₀,l₀⟩ := mem_nhds_iff.mp t₀
  obtain ⟨B₁,b₁,p₁,l₁⟩ := mem_nhds_iff.mp t₁
  let d : CollarData A := ⟨R₀,R₁,B₀,B₁,o₀,o₁,p₀,p₁,m₀,m₁,l₀,l₁,
    fun _ hr => (d₀ hr).trans a₀.symm, fun _ hr => (d₁ hr).trans a₁.symm,
    fun _ ht => b₀ ht,fun _ ht => b₁ ht⟩
  have aF := a₀.trans start
  have aG := a₁.trans finish
  have nF := External.sheets_normal_of_det F o w fi gi iF trF
  have nG := External.sheets_normal_of_det G o w fi gi iG trG
  obtain ⟨U,u₀,u₁,reg⟩ := regularize A ac d fi gi ef.contMDiff eg.contMDiff
    (aF ▸ iF) (aG ▸ iG) (aF ▸ nF) (aG ▸ nG)
  have h₀ := u₀.trans aF
  have h₁ := u₁.trans aG
  cases h₀
  cases h₁
  apply mu_of_fibers (U 0) o w s b (U 1) trF trG
  · intro i hi _
    exact signed_boundary U reg o w s b fi gi trF trG i hi
  · intro i hi hs
    exact parity_boundary U reg o w s b fi gi iF iG trF trG i hi hs

end SurfaceConcordance.Qiao.Full
