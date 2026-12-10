import ActualRigidSequence

/-! The same faithful seed, on the standard four-sphere, works for
every first band on its parameter and for every list of framed knots. -/
noncomputable section
open Function Set Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.FillTransport
open Rim Rim.History Rim.KnotAbelianization Labels
variable {g : ℕ} (hg : 3≤g)
local notation "pos" => (show 0<g by omega)
local notation "ori" => integralOrientation g pos
local notation "Σ₀" => closedSurface g pos
local notation "S₄" => roundSphere 4 (by decide) fourSphereOrientation

/-- A family of actual surgery sites on this fixed embedding, with the
same parametrized circles as the prescribed bands at every stage. -/
def FaithfulReplacements (B : Embedded Σ₀ S₄) (D : List (Band g)) : Prop :=
  ∀ (k : ℕ→LongArc) (s : ∀ i,Cutoff (k i)) (T : ∀ i,FramedTube (s i)),
    ∃ (q : surface g) (A : Fin D.length → Site Σ₀),
      (∀ i,(A i).knot=k i ∧ HEq (A i).cutoff (s i) ∧ HEq (A i).framed (preferred (T i)) ∧ AnnularCut.core (A i).cylinder=(D.get i).core ∧
        q∉AnnularCut.removed (A i).cylinder (A i).cutoff.d) ∧
      ∀ n : ℕ,let Y:=B.perform ((List.ofFn A).take n)
        Injective (Y.push q) ∧ Y.NormalizedAt q ∧ (integralHomology 1).map (TopCat.ofHom Y.section)=0

theorem sphere_histories {J : ClassicalKnot} (P : FramedPresentation J)
    (inc : OrientedCap.IncompressiblePeriphery J)
    (trans : PositiveTransitive ori) (smooth : SmoothRepresentatives ori)
    (tw : TwistAction Σ₀) (connected : DualGraphConnected Σ₀) (C : List (NonsepVertex Σ₀))
    (gen : tw.Generates C) (centerless : Subgroup.center (MappingClass Σ₀)=⊥) :
    ∃ (B : Embedded Σ₀ S₄), ∀ (head : Band g), IsPathConnected (range head.core)ᶜ →
      ∃ (F : Family pos head) (tail : List (Band g)),
        let D:=List.ofFn F.band ++ tail
        let classes:=D.map (Band.label ori)
        classes.Nodup ∧ classes.IsChain (MeetOnce Σ₀) ∧
        (∀ c∈classes,Nonseparating Σ₀ c) ∧ stabilizer Σ₀ classes=⊥ ∧ FaithfulReplacements hg B D := by
  obtain ⟨B,u,faith,norm⟩:=PolynomialSeed.all_genera P inc g pos
  refine ⟨B,fun head h => ?_⟩
  exact rigid_history ori (by omega) head h trans smooth tw connected C gen centerless B u faith norm

end EmbeddedSurfaces.Geometry.Seed.FillTransport
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.sphere_histories
