import OrderedLocal.Proof

/-! The independently verified coefficient-one ordered Euclidean simplex gives the
chart basis and the round orientation under the original geometric hypotheses. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.LocalOrientation
open ChartLocalization Rim.History.ProductChartTurn

theorem euclideanBasis (k : ℕ) : EuclideanSimplexBasis k :=
  IndependentOrientation.euclideanBasis k

theorem chartBasis (k : ℕ) (Y : Type) [TopologicalSpace Y] [T1Space Y] : ChartBasis k Y :=
  chartBasis_of_euclidean (euclideanBasis k)

theorem roundOrientation (k : ℕ) :
    ∃! o : Orientation (k+1) (StandardSphere (k+1)), IsRoundOrientation o :=
  unique_round (euclideanBasis k)

end EmbeddedSurfaces.Geometry.LocalOrientation

#print axioms EmbeddedSurfaces.Geometry.LocalOrientation.chartBasis
#print axioms EmbeddedSurfaces.Geometry.LocalOrientation.roundOrientation
#print axioms EmbeddedSurfaces.Geometry.LocalOrientation.euclideanBasis
