import VIIIKnotTailChart
import VIIIFrameNormal

noncomputable section
open Topology Set Function Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.KnotChoice.KnotClosure
open Rim RimIncidence Rim.Cutoff OrientedCap
/-- One ambient diffeomorphism preserves every parameter of the knot. The
normal sign is derived later using the positive meridional character. -/
def Parametrized : Prop := ∀ K : ClassicalKnot,
  ∃ (W : ClassicalKnot) (e : S₃ ≃ₘ⟮𝓡 3,𝓡 3⟯ S₃) (P : FramedPresentation W),
    (ContinuousMap.id S₃).Homotopic (e.toHomeomorph : C(_,_)) ∧
    (∀ x,e (K.val x)=W.val x) ∧
    ∀ t,P.arc.arc t=puncturedKnot W P.puncturePoint P.sourceAxes P.ambientAxes t

theorem parametrized (closure : ClosureSurjective) (extend : ExtendIsotopy) : Parametrized :=
  parameterized_presentation closure extend LongFrame.relativeTubular

theorem primitive (pres : Parametrized) (o₁ : Orientation 1 S₁) (o₃ : Orientation 3 S₃) :
    ClassicalSupply.PositiveGenerator o₁ o₃ := by
  intro K
  obtain ⟨W,h,P,_,pair,exactParam⟩:=pres K
  exact ClassicalSupply.positive_in_presentation h.toHomeomorph pair P o₁ o₃ exactParam

theorem oriented_model (pres : Parametrized) {o₁ : Orientation 1 S₁} {o₃ : Orientation 3 S₃}
    (J : Covered o₁ o₃) (inc : IncompressiblePeriphery J.knot) :
    ∃ m : OrientedLongModel J,IncompressiblePeriphery m.representative := by
  obtain ⟨W,h,F,_,pair,exactParam⟩:=pres J.knot
  let change:=(complementHomeomorph h.toHomeomorph (Homeomorph.refl S₁) pair).symm
  obtain ⟨P,_,sign⟩:=LongReflection.signed_parameter (J:=J) F exactParam change
  exact ⟨⟨W,P,change,sign⟩,incompressible_of_pair h.toHomeomorph pair inc⟩
end EmbeddedSurfaces.Geometry.KnotChoice.KnotClosure
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.KnotClosure.primitive
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.KnotClosure.oriented_model
