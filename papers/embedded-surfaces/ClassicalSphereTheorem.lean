import ConditionalSphereTheorem
import SpanningArcClassification

/-! The surface classification needed for the sphere theorem concerns the
two parametrized boundary circles alone. Proper spanning arcs can then
be compared by a separate boundary-relative surface theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.ConditionalSphere
open Rim.History Rim.History.ProductChartTurn KnotChoice Seed

/-- The original sphere theorem from surface, local homology and classical
knot inputs independent of the rim-surgery sites. The boundary classification
contains no marked spanning arc or fundamental-group hypothesis. -/
theorem of_classical_inputs
    (surfaces : ∀ g hg,SurfaceLaws g hg)
    (boundary : ∀ g (hg : 3≤g),SpanningArc.BoundaryClassification
      (closedSurface g (lt_of_lt_of_le (by decide : 0<3) hg)))
    (spanning : SpanningArc.Transitivity)
    (circleSimplex : ChartBasis 0 (StandardSphere 1))
    (threeSimplex : ChartBasis 2 (StandardSphere 3))
    (fourSimplex : ChartBasis 3 (StandardSphere 4))
    (knots : ∀ o₁ o₃,IsRoundOrientation o₁ → IsRoundOrientation o₃ → ClassicalInputs o₁ o₃) :
    Theorem_1_1 :=
  theorem_1_1 (fun g hg=>⟨surfaces g hg,SpanningArc.relative (boundary g hg) spanning⟩)
    circleSimplex threeSimplex fourSimplex knots

end EmbeddedSurfaces.Geometry.ConditionalSphere
#print axioms EmbeddedSurfaces.Geometry.ConditionalSphere.of_classical_inputs
