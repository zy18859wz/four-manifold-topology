import VIIIUniversalOrientation
import VIIISingleVertex
import VIIISpanningCut

/-! Assemble the finite twist diagram, the ordinary local theorem on
four branches, and cut-surface classification on the explicit models. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.SurfaceGenerators
open Seed Seed.FillTransport Labels Rim.History.ProductChartTurn SurfaceIntersection
variable (g : ℕ) (hg : 3≤g)
local notation "pos" => lt_of_lt_of_le (by decide : 0<3) hg
local notation "Σ" => closedSurface g pos

structure PolygonLaws where
  topological : ImageTransitive Σ
  smooth : SmoothImages g hg
  star : VertexCharts Σ
  dehn : DehnLaws Σ
  diagram : Diagram Σ (vertexTwists star dehn)
  centerless : Subgroup.center (MappingClass Σ)=⊥
  baer : SurfaceHomotopy.Baer Σ
  localization : GlobalLocal 2 (surface g)

def PolygonLaws.surface (h : PolygonLaws g hg) : ConditionalSphere.SurfaceLaws g hg where
  transitive a b ca cb := h.smooth a.core b.core a.smoothEmbedding b.smoothEmbedding ca.isConnected cb.isConnected
  representatives := smooth_representatives (integralOrientation g pos) pos h.diagram h.topological
  twists := vertexTwists h.star h.dehn
  connected := connected h.diagram h.topological
  generators := h.diagram.vertices
  generate := h.diagram.generates
  centerless := h.centerless
  simpleIsotopy := SurfaceHomotopy.simple_isotopy h.baer
  simplex := LocalOrientation.chartBasis 1 (Seed.surface g)
  localization := h.localization

def PolygonLaws.inputs (h : PolygonLaws g hg) (compactPairs : SurfaceBanks.Unparametrized Σ)
    (two : SurfaceBanks.BoundaryExtension) (rectangles : SurfaceSlit.LocalRectangles)
    (slitPairs : SurfaceSlit.UnmarkedSlits) (one : SurfaceSlit.SlitExtension) :
    ConditionalSphere.SurfaceInputs g hg where
  toSurfaceLaws:=h.surface g hg
  classification:=Rim.History.SpanningArc.relative (SurfaceBanks.classify pos h.topological compactPairs two)
    (SurfaceSlit.transitivity rectangles (SurfaceSlit.slit_classification slitPairs one))

end EmbeddedSurfaces.Geometry.SurfaceGenerators
#print axioms EmbeddedSurfaces.Geometry.SurfaceGenerators.PolygonLaws.surface
#print axioms EmbeddedSurfaces.Geometry.SurfaceGenerators.PolygonLaws.inputs
