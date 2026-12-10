import EmbeddedSurfaces.Geometry.SeedCollaredNonseparation

/-! Immersedness of the central circle in an intrinsic smooth annular
chart. In ordinary product coordinates the transverse complement is ℝ. -/
noncomputable section
open Set Function Topology ContinuousMap Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace EmbeddedSurfaces.Geometry.CollaredCircle
open MarkedAnnulusPaths
variable {X : Type} [TopologicalSpace X] [ChartedSpace (Euclid 2) X] [IsManifold (𝓡 2) ∞ X]
variable {S : C(Cylinder,X)} {d : ℝ} (M : Realization S d)

theorem smoothEmbedding : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (smoothCore M) := by
  refine ⟨⟨ℝ,inferInstance,inferInstance,?_⟩,(chartMap_open M).isEmbedding.comp (isEmbedding_prodMkLeft (0:ℝ))⟩
  intro z
  let a:=chartAt (Euclid 1) z
  let b:=a.prod (OpenPartialHomeomorph.refl ℝ)
  let J : (Euclid 1 × ℝ) ≃L[ℝ] Euclid 2 := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod,finrank_euclideanSpace_fin])
  let B:=M.chart.toOpenPartialHomeomorph
  let t:=(B.trans b).trans J.toHomeomorph.toOpenPartialHomeomorph
  have tr (w : Circle) : B (smoothCore M w)=(w,(0:ℝ)) := M.chart.right_inv (M.onto ▸ mem_univ _)
  have trm (w : Circle) : smoothCore M w∈B.source := M.chart.map_target (M.onto ▸ mem_univ _)
  have ss (w : Circle) (hw : w∈a.source) : smoothCore M w∈t.source := by
    refine ⟨⟨trm w,?_⟩,mem_univ _⟩; change B (smoothCore M w)∈b.source; rw [tr]
    exact ⟨hw,mem_univ _⟩
  apply IsImmersionAtOfComplement.mk_of_charts J a t (mem_chart_source ..) (ss _ (mem_chart_source ..))
    (IsManifold.chart_mem_maximalAtlas _)
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · have h : ContMDiffOn Rim.annulusModel 𝓘(ℝ,Euclid 1 × ℝ) ∞ b b.source := by
        exact ((contMDiffOn_chart (I:=𝓡 1) (x:=z)).comp contMDiffOn_fst (fun (x : Circle × ℝ) (hx : x∈b.source) => hx.1)).prodMk_space contMDiffOn_snd
      exact J.contDiff.contMDiff.comp_contMDiffOn ((h.comp
        (M.chart.contMDiffOn_toFun.mono inter_subset_left) inter_subset_right).mono inter_subset_left)
    · have h : ContMDiffOn 𝓘(ℝ,Euclid 1 × ℝ) Rim.annulusModel ∞ b.symm b.target := by
        exact ((contMDiffOn_chart_symm (I:=𝓡 1) (x:=z)).comp contDiff_fst.contMDiff.contMDiffOn (fun (x : Euclid 1 × ℝ) (hx : x∈b.target) => hx.1)).prodMk contDiff_snd.contMDiff.contMDiffOn
      exact ((M.chart.contMDiffOn_invFun.comp (h.mono inter_subset_left) inter_subset_right).comp
        J.symm.contDiff.contMDiff.contMDiffOn inter_subset_right)
  · exact fun w h => ss w h
  · intro u hu
    rw [OpenPartialHomeomorph.extend_target] at hu
    have h : u∈a.target := hu.1
    change J (b (B (smoothCore M (a.symm u))))=J (u,0)
    rw [tr]
    exact congrArg J (Prod.ext (a.right_inv h) rfl)
end EmbeddedSurfaces.Geometry.CollaredCircle
#print axioms EmbeddedSurfaces.Geometry.CollaredCircle.smoothEmbedding
