import SurfaceConcordance.SevenBall
import SurfaceConcordance.SevenExteriorNull

/-! The actual product of metric unit two-spheres, in the smooth product
structure and the Euclidean four-dimensional convention for summing disks. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Band Set Filter Topology Geometric Manifold Exterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
abbrev PairSpace := Round × Round
abbrev SphereModel := Euc 2 × Euc 2
abbrev pairModel := (𝓡 2).prod (𝓡 2)
def sphereStraighten : SphereModel ≃L[ℝ] Euc 4 := ContinuousLinearEquiv.ofFinrankEq
  (by simp [SphereModel,Euc,Module.finrank_prod])


def sphereCoords (z : Round × Round) : OpenPartialHomeomorph (Round × Round) (Euc 4) :=
  (chartAt (ModelProd (Euc 2) (Euc 2)) z).trans sphereStraighten.toHomeomorph.toOpenPartialHomeomorph

@[instance_reducible]
def sphereAtlas : ChartedSpace (Euc 4) (Round × Round) where
  atlas := range sphereCoords
  chartAt := sphereCoords
  mem_chart_source z := ⟨mem_chart_source _ _,mem_univ _⟩
  chart_mem_atlas := mem_range_self

attribute [local instance] sphereAtlas

theorem sphereManifold  :
    IsManifold (𝓡 4) ∞ (Round × Round) := by
  apply isManifold_of_contDiffOn
  rintro a b ⟨x,rfl⟩ ⟨y,rfl⟩
  have hd := ((contDiffGroupoid ∞ pairModel).compatible (chart_mem_atlas (ModelProd (Euc 2) (Euc 2)) x)
    (chart_mem_atlas (ModelProd (Euc 2) (Euc 2)) y)).1
  refine sphereStraighten.contDiff.comp_contDiffOn (hd.comp sphereStraighten.symm.contDiff.contDiffOn ?_)
  intro u hu
  exact ⟨⟨hu.1.1.2,hu.1.2.1⟩,sphereStraighten.symm u,rfl⟩

attribute [local instance] sphereManifold

theorem sphereTo : ContMDiff pairModel (𝓡 4) ∞ (id : Round × Round → Round × Round) := by
  intro x
  apply contMDiffAt_iff_target.mpr
  exact ⟨continuousAt_id,sphereStraighten.contDiff.contMDiff.contMDiffAt.comp x
    (f:=extChartAt pairModel x) contMDiffAt_extChartAt⟩

theorem sphereFrom : ContMDiff (𝓡 4) pairModel ∞ (id : Round × Round → Round × Round) := by
  intro x
  refine contMDiffAt_iff_target.mpr ⟨continuousAt_id,?_⟩
  have eq : (extChartAt pairModel x : Round × Round → SphereModel) ∘ id =
      sphereStraighten.symm ∘ (extChartAt (𝓡 4) x) := by
    funext y
    exact (sphereStraighten.symm_apply_apply (chartAt (ModelProd (Euc 2) (Euc 2)) x y)).symm
  simp only [id_eq]
  rw [eq]
  exact sphereStraighten.symm.contDiff.contMDiff.contMDiffAt.comp x contMDiffAt_extChartAt

def sphereEquiv : Diffeomorph pairModel (𝓡 4) (Round × Round) (Round × Round) ∞ where
  toEquiv := Equiv.refl _
  contMDiff_toFun := sphereTo
  contMDiff_invFun := sphereFrom

end SurfaceConcordance.GraphBuild.Stabilize

