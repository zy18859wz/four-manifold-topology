import MarkedParitySeed
import AnchoredSphereAssembly

/-! Anchored actual sphere surgeries in every genus at least three.
A single framed long-knot presentation supplies all the preliminary knots.
The hypotheses after the replacements refer to the chosen physical cuts
and the subsequent local knots. -/
noncomputable section
open Set Function Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
namespace EmbeddedSurfaces.Geometry.Seed.FillTransport
open Rim Rim.History Labels RecognizedTower RimIncidence
variable {g : ℕ} (hg : 3≤g)
local notation "pos" => (show 0<g by omega)
local notation "ori" => integralOrientation g pos
local notation "Σ₀" => closedSurface g pos
local notation "S₄" => roundSphere 4 (by decide) fourSphereOrientation

/-- The first band, all interim normalizations, and final conditional rigidity
refer to the same constructed embedding in the standard four-sphere. -/
theorem marked_sphere_histories {J : ClassicalKnot} (P : FramedPresentation J)
    (inc : OrientedCap.IncompressiblePeriphery J) (localFacts : EvenReflectKnot.LocalFacts P.cutoff)
    (trans : PositiveTransitive ori) (smooth : SmoothRepresentatives ori)
    (tw : TwistAction Σ₀) (connected : DualGraphConnected Σ₀) (C : List (NonsepVertex Σ₀))
    (gen : tw.Generates C) (centerless : Subgroup.center (MappingClass Σ₀)=⊥) :
    ∃ (B : Embedded Σ₀ S₄) (u : surface g) (head : Band g) (p : Path u (head.core 1)),
      MarkedParitySeed.Prepared pos B u head p ∧ OnRigidBands ori B hg head := by
  obtain ⟨B,u,b,p,ready⟩ := MarkedParitySeed.all_genera P.arc P.cutoff P.tube
    (P.infinite inc (KnotAbelianization.preferred P.tube)) localFacts g hg
  refine ⟨B,u,b,p,ready,?_⟩
  obtain ⟨away,conn,n,inj,tf,clean,reflect⟩ := ready
  exact assemble ori B u n inj tf (MarkedParitySeed.based ori b p) clean reflect hg b conn rfl
    trans smooth tw connected C gen centerless

end EmbeddedSurfaces.Geometry.Seed.FillTransport
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.marked_sphere_histories
