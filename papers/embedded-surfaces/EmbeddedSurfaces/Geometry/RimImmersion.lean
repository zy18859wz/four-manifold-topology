import EmbeddedSurfaces.Geometry.Statements
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Transport an immersion germ by a partial diffeomorphism of the ambient
manifold. The transverse model is preserved. -/

noncomputable section

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace EmbeddedSurfaces.Geometry.Rim

variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  {S X : Type} [TopologicalSpace S] [ChartedSpace A S] [TopologicalSpace X] [ChartedSpace B X]
  [IsManifold 𝓘(ℝ, A) ∞ S] [IsManifold 𝓘(ℝ, B) ∞ X]

/-- Local ambient changes of coordinates transport the parametrized immersion,
including its constant transverse model. -/
theorem postcomposePartial {f : S → X} {x : S} (hcont : Continuous f)
    (h : IsImmersionAtOfComplement C 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f x)
    (d : PartialDiffeomorph 𝓘(ℝ, B) 𝓘(ℝ, B) X X ∞) (hx : f x ∈ d.source) :
    IsImmersionAtOfComplement C 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ (d ∘ f) x := by
  let U := f ⁻¹' d.source
  have hU : IsOpen U := d.open_source.preimage hcont
  let a := h.domChart.restr U
  let b := d.symm.toOpenPartialHomeomorph.trans h.codChart
  have ha : a.source = h.domChart.source ∩ U := by
    simp [a, OpenPartialHomeomorph.restr_source, hU.interior_eq]
  have hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, B) ∞ X := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
        (d.contMDiffOn_invFun.mono inter_subset_left) inter_subset_right
    · exact d.contMDiffOn_toFun.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mono inter_subset_left)
        inter_subset_right
  apply IsImmersionAtOfComplement.mk_of_charts h.equiv a b
  · rw [ha]; exact ⟨h.mem_domChart_source, hx⟩
  · exact ⟨d.map_source hx, by
      change d.toPartialEquiv.symm (d (f x)) ∈ h.codChart.source
      rw [d.left_inv hx]; exact h.mem_codChart_source⟩
  · exact restr_mem_maximalAtlas (contDiffGroupoid ∞ 𝓘(ℝ, A)) h.domChart_mem_maximalAtlas hU
  · exact hb
  · intro y hy
    rw [ha] at hy
    exact ⟨d.map_source hy.2, by
      change d.toPartialEquiv.symm (d (f y)) ∈ h.codChart.source
      rw [d.left_inv hy.2]; exact h.source_subset_preimage_source hy.1⟩
  · intro y hy
    have hyv := (a.extend 𝓘(ℝ, A)).map_target hy
    rw [OpenPartialHomeomorph.extend_source, ha] at hyv
    change h.domChart.symm y ∈ h.domChart.source ∩ U at hyv
    have hy' : y ∈ (h.domChart.extend 𝓘(ℝ, A)).target := by
      rw [OpenPartialHomeomorph.extend_target] at hy ⊢
      exact ⟨hy.1.1, hy.2⟩
    change h.codChart (d.toPartialEquiv.symm (d (f (h.domChart.symm y)))) = _
    rw [d.left_inv hyv.2]
    exact h.writtenInCharts hy'

end EmbeddedSurfaces.Geometry.Rim
