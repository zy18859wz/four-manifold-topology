import SurfaceConcordance.EightQiaoSmooth

/-! Lemma 3.3 for arbitrary circle-valued immersed tracks. All four faces
are frozen during smoothing. The final relative set is one open neighbourhood
of the boundary, uniform in the deformation parameter. -/
noncomputable section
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

attribute [local instance] GraphBuild.Separation.angularAtlas GraphBuild.Separation.angularManifold

/-- An arbitrary immersed track as in §3, with both endpoint maps specified
and with no restrictions on the circle winding or on the interior clock.
The signed sum is formed using the original image subgroup. -/
theorem lemma_3_3 (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    (s : S) {x : X} (b : Path x (f s))
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (imm : IsCircleImmersion F.map)
    (tr : ∀ r, HeightSigns.frameVolume (frame F o w r) ≠ 0)
    (triple : ∀ u v r, F.map u = F.map v → F.map u = F.map r → u = v ∨ u = r ∨ v = r)
    (zero : letI := finite ef.isEmbedding.injective eg.isEmbedding.injective F imm o w tr
            mu F o w s b = 0) :
    ∃ U : I → Track (flat f) (flat g), U 0 = F ∧ IsCircleEmbedding (U 1).map ∧
      ContMDiff ((𝓡∂ 1).prod (cyl 2)) raisedTrackModel ∞ (fun z : Box S => (U z.1).map z.2) ∧
      ∃ V : Set (S × I), IsOpen V ∧ circleEnds S ⊆ V ∧ ∀ r, EqOn (U r).map F.map V := by
  letI := finite ef.isEmbedding.injective eg.isEmbedding.injective F imm o w tr
  obtain ⟨R,rel,emb⟩ := to_level F o w s b ef eg imm tr triple zero
  obtain ⟨T,start,finish,c⟩ := tracks_to_level F R rel emb
  obtain ⟨A,ac,a₀,a₁,r₀,r₁,t₀,t₁⟩ := Track.uniformize T c
  obtain ⟨R₀,d₀,o₀,m₀⟩ := mem_nhds_iff.mp r₀
  obtain ⟨R₁,d₁,o₁,m₁⟩ := mem_nhds_iff.mp r₁
  obtain ⟨B₀,b₀,p₀,l₀⟩ := mem_nhds_iff.mp t₀
  obtain ⟨B₁,b₁,p₁,l₁⟩ := mem_nhds_iff.mp t₁
  let d : CollarData A := ⟨R₀,R₁,B₀,B₁,o₀,o₁,p₀,p₁,m₀,m₁,l₀,l₁,
    fun _ hr => (d₀ hr).trans a₀.symm,fun _ hr => (d₁ hr).trans a₁.symm,
    fun _ ht => b₀ ht,fun _ ht => b₁ ht⟩
  have i₀ : IsCircleImmersion (A 0).map := by rw [a₀,start]; exact imm
  have i₁ : IsCircleImmersion (A 1).map := by rw [a₁]; exact finish.2
  obtain ⟨U,u₀,u₁,sm,bot,top⟩ := smooth_collared A ac d ef.contMDiff eg.contMDiff i₀ i₁
  have init : U 0 = F := u₀.trans (a₀.trans start)
  obtain ⟨V₀,e₀,h₀,v₀⟩ := mem_nhds_iff.mp bot
  obtain ⟨V₁,e₁,h₁,v₁⟩ := mem_nhds_iff.mp top
  refine ⟨U,init,by rw [u₁,a₁]; exact finish,sm,Prod.snd ⁻¹' (V₀ ∪ V₁),
    (h₀.union h₁).preimage continuous_snd,?_,?_⟩
  · rintro ⟨z,t⟩ (h|h)
    · exact Or.inl (show t ∈ V₀ by rw [show t = 0 from h]; exact v₀)
    · exact Or.inr (show t ∈ V₁ by rw [show t = 1 from h]; exact v₁)
  · rintro r ⟨z,t⟩ (h|h)
    · rw [← init]
      exact (e₀ h r z).trans (e₀ h 0 z).symm
    · rw [← init]
      exact (e₁ h r z).trans (e₁ h 0 z).symm

end SurfaceConcordance.Qiao.Full
