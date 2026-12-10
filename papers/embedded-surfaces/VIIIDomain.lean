import VIIIPeripheralComparison

/-! The only use of invariance of domain is on the open interior of a
three-dimensional solid torus. The model dimension is calculated here. -/
noncomputable section
open Function Topology
namespace EmbeddedSurfaces.Geometry.PhaseVIII
open Rim.OrientedCap.TorusLevels

/-- Brouwer invariance of domain on boundaryless manifolds of equal finite
real dimension. The atlas models may be different real vector spaces. -/
def InvarianceOfDomain : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    Module.finrank ℝ E = Module.finrank ℝ F →
    ∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
      [ChartedSpace E M] [ChartedSpace F N] (f : C(M,N)), Injective f → IsOpenMap f

theorem solid_openness (h : InvarianceOfDomain) : InteriorOpenness := by
  let U : TopologicalSpace.Opens ℂ:=⟨Metric.ball (0:ℂ) 1,Metric.isOpen_ball⟩
  letI : ChartedSpace ℂ (Metric.ball (0:ℂ) 1) := inferInstanceAs (ChartedSpace ℂ U)
  letI : ChartedSpace (Euclid 1 × ℂ) (Circle × Metric.ball (0:ℂ) 1) := prodChartedSpace (Euclid 1) Circle ℂ _
  exact h (Euclid 1 × ℂ) (Euclid 3) (by simp [Euclid,Module.finrank_prod]) _ _
end EmbeddedSurfaces.Geometry.PhaseVIII
#print axioms EmbeddedSurfaces.Geometry.PhaseVIII.solid_openness
