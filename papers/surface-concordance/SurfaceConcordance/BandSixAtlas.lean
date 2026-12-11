import SurfaceConcordance.BandSixCircle

/-! A Euclidean four-dimensional smooth atlas on N × ℝ/ℤ. In the
ordinary product model and in this atlas the identity is smooth. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]

attribute [local instance] angularAtlas angularManifold

abbrev Pair := Euc 3 × ℝ
abbrev pm := (𝓡 3).prod 𝓘(ℝ,ℝ)
def straighten : Pair ≃L[ℝ] Euc 4 := ContinuousLinearEquiv.ofFinrankEq
  (by simp [Pair,Euc,Module.finrank_prod])

variable [ChartedSpace (Euc 3) N]
def coords (z : N × Ang) : OpenPartialHomeomorph (N × Ang) (Euc 4) :=
  (chartAt (ModelProd (Euc 3) ℝ) z).trans straighten.toHomeomorph.toOpenPartialHomeomorph

@[instance_reducible]
def productAtlas : ChartedSpace (Euc 4) (N × Ang) where
  atlas := range coords
  chartAt := coords
  mem_chart_source z := ⟨mem_chart_source _ _,mem_univ _⟩
  chart_mem_atlas := mem_range_self

attribute [local instance] productAtlas

theorem productManifold [IsManifold (𝓡 3) ∞ N] :
    IsManifold (𝓡 4) ∞ (N × Ang) := by
  apply isManifold_of_contDiffOn
  rintro a b ⟨x,rfl⟩ ⟨y,rfl⟩
  have hd := ((contDiffGroupoid ∞ pm).compatible (chart_mem_atlas (ModelProd (Euc 3) ℝ) x)
    (chart_mem_atlas (ModelProd (Euc 3) ℝ) y)).1
  refine straighten.contDiff.comp_contDiffOn (hd.comp straighten.symm.contDiff.contDiffOn ?_)
  intro u hu
  exact ⟨⟨hu.1.1.2,hu.1.2.1⟩,straighten.symm u,rfl⟩

attribute [local instance] productManifold

theorem toEuclidean : ContMDiff pm (𝓡 4) ∞ (id : N × Ang → N × Ang) := by
  intro x
  apply contMDiffAt_iff_target.mpr
  exact ⟨continuousAt_id,straighten.contDiff.contMDiff.contMDiffAt.comp x
    (f:=extChartAt pm x) contMDiffAt_extChartAt⟩

theorem fromEuclidean : ContMDiff (𝓡 4) pm ∞ (id : N × Ang → N × Ang) := by
  intro x
  refine contMDiffAt_iff_target.mpr ⟨continuousAt_id,?_⟩
  have eq : (extChartAt pm x : N × Ang → Pair) ∘ id =
      straighten.symm ∘ (extChartAt (𝓡 4) x) := by
    funext y
    exact (straighten.symm_apply_apply (chartAt (ModelProd (Euc 3) ℝ) x y)).symm
  simp only [id_eq]
  rw [eq]
  exact straighten.symm.contDiff.contMDiff.contMDiffAt.comp x contMDiffAt_extChartAt

def productEquiv : Diffeomorph pm (𝓡 4) (N × Ang) (N × Ang) ∞ where
  toEquiv := Equiv.refl _
  contMDiff_toFun := toEuclidean
  contMDiff_invFun := fromEuclidean

end SurfaceConcordance.GraphBuild.Separation

