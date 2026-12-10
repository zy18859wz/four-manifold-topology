import VIIIPolygonLaws
import VIIIManifoldOrientation

/-! The top-dimensional homology of the surface, the markings of the
two banks, and transitivity of spanning arcs are derived separately. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.PhaseVIII
open Seed Seed.FillTransport Labels SurfaceGenerators SurfaceIntersection Rim.History
abbrev parameter (g : ℕ) (hg : 3≤g) := closedSurface g (lt_of_lt_of_le (by decide : 0<3) hg)

structure MappingTheorems (g : ℕ) (hg : 3≤g) where
  topological : ImageTransitive (parameter g hg)
  smooth : SmoothImages g hg
  star : VertexCharts (parameter g hg)
  dehn : DehnLaws (parameter g hg)
  diagram : Diagram (parameter g hg) (vertexTwists star dehn)
  centerless : Subgroup.center (MappingClass (parameter g hg))=⊥
  baer : SurfaceHomotopy.Baer (parameter g hg)

def MappingTheorems.laws {g : ℕ} {hg : 3≤g} (m : MappingTheorems g hg) (orient : FundamentalClassTheorem) :
    ConditionalSphere.SurfaceLaws g hg :=
  (PolygonLaws.mk m.topological m.smooth m.star m.dehn m.diagram m.centerless m.baer
    (localization orient (parameter g hg))).surface g hg

/-- The classification of the two unparametrized banks is independent of
the choice of based connecting arc. -/
theorem banks {g : ℕ} {hg : 3≤g} (m : MappingTheorems g hg)
    (cut : SurfaceBanks.Unparametrized (parameter g hg)) (ext : SurfaceBanks.BoundaryExtension) :
    SpanningArc.BoundaryClassification (parameter g hg) :=
  SurfaceBanks.classify _ m.topological cut ext

end EmbeddedSurfaces.Geometry.PhaseVIII
#print axioms EmbeddedSurfaces.Geometry.PhaseVIII.MappingTheorems.laws
#print axioms EmbeddedSurfaces.Geometry.PhaseVIII.banks
