module

public import Formal.Complex

@[expose] public section
noncomputable section
namespace Niu

open Filter Set Topology
open scoped Manifold ContDiff

local notation "IC" => 𝓘(ℂ, EucC2)
local notation "IR" => 𝓘(ℝ, Euc4)
local notation "ICR" => 𝓘(ℝ, EucC2)

/-- A choice of real linear coordinates for complex dimension two. -/
theorem realModel : Nonempty (EucC2 ≃L[ℝ] Euc4) := by
  apply FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
  rw [← Module.finrank_mul_finrank ℝ ℂ EucC2,Complex.finrank_real_complex,
    finrank_euclideanSpace,finrank_euclideanSpace]
  decide

variable (N : Type) [TopologicalSpace N] [ChartedSpace EucC2 N]

/-- Use a single real coordinate change on every complex chart in the chosen cover. -/
@[instance_reducible]
def underlyingRealCharts (e : EucC2 ≃L[ℝ] Euc4) : ChartedSpace Euc4 N where
  atlas := range (fun x : N => chartAt EucC2 x ≫ₕ e.toHomeomorph.toOpenPartialHomeomorph)
  chartAt x := chartAt EucC2 x ≫ₕ e.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := ⟨mem_chart_source _ x,trivial⟩
  chart_mem_atlas x := ⟨x,rfl⟩

theorem underlyingRealSmooth [IsManifold IC ∞ N] (e : EucC2 ≃L[ℝ] Euc4) :
    letI := underlyingRealCharts N e
    IsManifold IR ∞ N := by
  let _ := underlyingRealCharts N e
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  have hc := ((contDiffGroupoid ∞ IC).compatible
    (chart_mem_atlas EucC2 x) (chart_mem_atlas EucC2 y)).1
  refine e.contDiff.comp_contDiffOn ((hc.restrict_scalars ℝ).comp e.symm.contDiff.contDiffOn ?_)
  intro z hz
  exact ⟨⟨hz.1.1.2,hz.1.2.1⟩,e.symm z,rfl⟩

theorem underlyingRealCompatible (e : EucC2 ≃L[ℝ] Euc4) :
    letI := underlyingRealCharts N e
    RealCompatible N := by
  let _ := underlyingRealCharts N e
  constructor
  · intro x
    refine contMDiffAt_iff.mpr ⟨continuousAt_id,?_⟩
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiff.contDiffAt.congr_of_eventuallyEq
    filter_upwards [extChartAt_target_mem_nhds (I := ICR) x] with z hz
    exact congrArg e ((extChartAt ICR x).right_inv hz)
  · intro x
    refine contMDiffAt_iff.mpr ⟨continuousAt_id,?_⟩
    apply ContDiffAt.contDiffWithinAt
    apply e.symm.contDiff.contDiffAt.congr_of_eventuallyEq
    filter_upwards [extChartAt_target_mem_nhds (I := IR) x] with z hz
    apply e.injective
    rw [e.apply_symm_apply]
    exact (extChartAt IR x).right_inv hz

/-- Every complex surface has a compatible real four-dimensional smooth atlas. -/
theorem realAtlas [IsManifold IC ∞ N] :
    ∃ (_ : ChartedSpace Euc4 N) (_ : IsManifold IR ∞ N), RealCompatible N := by
  obtain ⟨e⟩ := realModel
  exact ⟨underlyingRealCharts N e, underlyingRealSmooth N e, underlyingRealCompatible N e⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace EucC2 M]
  [ht : T2Space M] [hs : SecondCountableTopology M] [hc : ConnectedSpace M]
  [hk : CompactSpace M] [hm : IsManifold IC ∞ M]

include ht hs hc hk hm

theorem realization_of_ch (ha : E8Orientation) (h : E8Metric) (hch : ComplexHyperbolic M) :
    ∃ (_ : ChartedSpace Euc4 M) (_ : IsManifold IR ∞ M),
      RealCompatible M ∧ Nonempty (Orientation M) ∧ HasNegativeCurvature M := by
  obtain ⟨atlas, smooth, hr⟩ := realAtlas M
  have ho := ha M hch
  exact ⟨atlas, smooth, hr, ho, negative_of_ch h hch hr⟩

end Niu
