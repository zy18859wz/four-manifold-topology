import VIIISurfaceGenerators
import VIIITransverseIntersection
import VIIICircleHomotopy

/-! Ordinary compact surface inputs for the existing sphere and ambient
theorems. The finite twist diagram yields global connectedness and smooth
representatives. Free homotopy is taken on maps with circle domain. -/
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace EmbeddedSurfaces.Geometry.SurfaceGenerators
open Labels Seed Seed.FillTransport SurfaceIntersection Rim.History.ProductChartTurn

variable (g : ℕ) (hg : 3≤g)
local notation "pos" => lt_of_lt_of_le (by decide : 0<3) hg
local notation "S" => closedSurface g pos

/-- A change of smooth coordinates between the images of two
nonseparating smooth embedded circles, with no annular chart in its data. -/
def SmoothImages : Prop :=
  ∀ (a b : C(Circle,surface g)),
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ a → IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ b →
    IsConnected (range a)ᶜ → IsConnected (range b)ᶜ →
    ∃ f : Diff g, Preserves (X:=S) (Y:=S) f.toHomeomorph ∧ f '' range a=range b

/-- Ordinary facts on the given closed parameter surface. The graph input
is finite; the twist growth law refers to conventional transverse minima. -/
structure Inputs where
  topological : ImageTransitive S
  smooth : SmoothImages g hg
  resolve : ResolveFinite S
  dehn : DehnLaws S
  diagram : Diagram S (dehnAction resolve dehn)
  centerless : Subgroup.center (MappingClass S)=⊥
  baer : SurfaceHomotopy.Baer S
  simplex : ChartBasis 1 (surface g)
  localization : GlobalLocal 2 (surface g)

def Inputs.toSurfaceLaws (h : Inputs g hg) : ConditionalSphere.SurfaceLaws g hg where
  transitive a b ca cb := h.smooth a.core b.core a.smoothEmbedding b.smoothEmbedding ca.isConnected cb.isConnected
  representatives := smooth_representatives (integralOrientation g pos) pos h.diagram h.topological
  twists := dehnAction h.resolve h.dehn
  connected := connected h.diagram h.topological
  generators := h.diagram.vertices
  generate := h.diagram.generates
  centerless := h.centerless
  simpleIsotopy := SurfaceHomotopy.simple_isotopy h.baer
  simplex := h.simplex
  localization := h.localization

end EmbeddedSurfaces.Geometry.SurfaceGenerators
#print axioms EmbeddedSurfaces.Geometry.SurfaceGenerators.Inputs.toSurfaceLaws
