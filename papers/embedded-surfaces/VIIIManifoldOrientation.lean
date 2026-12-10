import VIIIGlobalLocalization

/-! Only the classical closed-manifold theorem is assumed here. The
integral global generator of a ClosedOriented rules out the zero case. -/
noncomputable section
open Function Topology Manifold
open scoped Manifold ContDiff
namespace EmbeddedSurfaces.Geometry.PhaseVIII
open Rim.History.ProductChartTurn

/-- The integral orientation theorem for a compact connected smooth
boundaryless d-manifold (d positive): its ordinary top homology vanishes
or it localizes isomorphically at every point. No orientation is required. -/
def FundamentalClassTheorem : Prop :=
  ∀ (k : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Euclid (k+1)) Y]
    [IsManifold (𝓡 (k+1)) ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [CompactSpace Y] [ConnectedSpace Y],
    Subsingleton (Homology (k+1) Y) ∨ GlobalLocal (k+1) Y

theorem localization (h : FundamentalClassTheorem) {k : ℕ} (X : ClosedOriented (k+1)) :
    GlobalLocal (k+1) X.carrier := by
  rcases h k X.carrier with zero|iso
  · have eqn : X.orientation 0=X.orientation 1 := zero.elim .. 
    exact (zero_ne_one (X.orientation.injective eqn)).elim
  · exact iso
end EmbeddedSurfaces.Geometry.PhaseVIII
#print axioms EmbeddedSurfaces.Geometry.PhaseVIII.localization
