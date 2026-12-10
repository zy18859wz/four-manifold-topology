import VIIIDiscreteKnotSupply

/-! The classical Alexander invariant G′/G″ with the action of a positive
meridian, and its identification with homology of the actual cyclic cover. -/
noncomputable section
open Function
namespace EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
open SeifertGeometry Kleinian

/-- Abelianization of a normal subgroup with the distinguished ambient
element acting by conjugation. -/
def NormalModule {G : Type*} [Group G] (N : Subgroup G) (_ : G) :=
  Additive (Group.Abelianization N)

instance {G : Type*} [Group G] (N : Subgroup G) (m : G) :
    AddCommGroup (NormalModule N m) :=
  inferInstanceAs (AddCommGroup (Additive (Group.Abelianization N)))

def action {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (m : G) :
    NormalModule N m ≃+ NormalModule N m :=
  MulEquiv.toAdditive (MulAut.conjNormal (H:=N) m).abelianizationCongr

instance {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (m : G) :
    Module (LaurentPolynomial ℤ) (NormalModule N m) :=
  LaurentAction.moduleOf (action N m)

theorem variable_smul {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (m : G)
    (x : NormalModule N m) :
    (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • x = action N m x :=
  LaurentAction.variable_apply _ _

private def replace {G : Type*} [Group G] (N H : Subgroup G) [N.Normal] [H.Normal]
    (m : G) (e : N = H) :
    NormalModule N m ≃ₗ[LaurentPolynomial ℤ] NormalModule H m := by
  subst H
  exact LinearEquiv.refl ..

/-- An ordinary based positive meridian in the open complement. -/
structure Meridian (K : ClassicalKnot) where
  point : OpenComplement K.val
  loop : Path point point
  positive : IsPositiveMeridian K.val (round 0) (round 2) loop.toContinuousMap

abbrev Meridian.group {K : ClassicalKnot} (p : Meridian K) :=
  (FundamentalGroup (OpenComplement K.val) p.point)ᵐᵒᵖ

def Meridian.word {K : ClassicalKnot} (p : Meridian K) : p.group :=
  MulOpposite.op (FundamentalGroup.fromPath (.mk p.loop))

/-- The commutator quotient of the ordinary based knot group, in traversal
order, acted on by the chosen positive meridian. -/
abbrev Invariant {K : ClassicalKnot} (p : Meridian K) :=
  NormalModule (commutator p.group) p.word

def meridian {K : ClassicalKnot} (P : MeridianCover K.val (round 0) (round 2)) :
    Meridian K := ⟨P.basepoint, P.meridianPath, P.positive⟩

/-- The intrinsic knot invariant is the integral Laurent module of the
meridional cover, for the same positive sign on both sides. -/
def comparison {K : ClassicalKnot} (P : MeridianCover K.val (round 0) (round 2)) :
    P.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] Invariant (meridian P) := by
  let a := P.traversalMarking
  have eqn : a.character.ker = commutator P.TraversalGroup :=
    P.coordinateCharacter_ker (MulEquiv.refl _)
  let toKernel : Alexander.Carrier a ≃ₗ[LaurentPolynomial ℤ] NormalModule a.character.ker a.meridian :=
    LinearEquiv.refl ..
  exact P.alexanderComparison.trans (toKernel.trans (replace a.character.ker (commutator P.TraversalGroup) a.meridian eqn))

end EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten

#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.variable_smul
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.comparison
