import MeridionalComparison
import EmbeddedSurfaces.Paper.GeometricSurgery
import EmbeddedSurfaces.Geometry.RimSection
import EmbeddedSurfaces.Geometry.RimKnot
import EmbeddedSurfaces.Algebra.CharacterEquiv

/-! Laurent homology of the actual smooth untwisted replacement from its open
cover, evaluated on coordinate meridians and on the old parallel. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.MeridianCover
open OAI.AlgebraicTopology.VanKampen RimIncidence
variable {n : ℕ} {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
  {f : Y → X} {oY : Orientation n Y} {oX : Orientation (n+2) X} (P : MeridianCover f oY oX)

/-- Move the cover's fundamental group basepoint to the chart basepoint. -/
def atPoint (x : OpenComplement f) : P.TraversalGroup ≃* Loops (OpenComplement f) x := by
  letI := P.onto.pathConnectedSpace P.covering.continuous
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath P.basepoint x)).op

/-- Evaluation of covering monodromy in specified based group coordinates. -/
def inCoordinates {H : Type} [Group H] (e : P.TraversalGroup ≃* H) : H →* Zc :=
  P.traversalMarking.character.comp e.symm.toMonoidHom

def withCoordinateMeridian {H : Type} [Group H] (e : P.TraversalGroup ≃* H) (m : H)
    (hp : P.inCoordinates e m = .ofAdd 1) : Alexander.Marking H :=
  ⟨P.inCoordinates e,m,hp⟩

/-- A loop measuring +1 by the signed cover suffices to test equality of two
characters, even when the loop is not a chosen meridian representative. -/
theorem character_unique_at (g : P.TraversalGroup) (hg : P.traversalMarking.character g = .ofAdd 1)
    (χ : P.TraversalGroup →* Zc) (ht : χ g = .ofAdd 1) : χ = P.traversalMarking.character := by
  let θ := P.traversalMarking.character
  let m := P.traversalMarking.meridian
  let q := (zpowersHom Zc (χ m)).comp θ
  have hθ : θ m = .ofAdd 1 := P.traversalMarking.positive
  have hq : q m = χ m := by change (χ m) ^ (θ m).toAdd = _; rw [hθ]; simp
  have hn := P.traversalCharacter_unique (χ * q⁻¹ * θ) (by
    change χ m * (q m)⁻¹ * θ m = _
    rw [hq, mul_inv_cancel, one_mul, hθ])
  have hm := DFunLike.congr_fun hn g
  change χ g * (q g)⁻¹ * θ g = θ g at hm
  have h : χ g = q g := mul_inv_eq_one.mp (mul_right_cancel (hm.trans (one_mul _).symm))
  have hqg : q g = χ m := by change (χ m) ^ (θ g).toAdd = _; rw [show θ g = _ from hg]; simp
  exact P.traversalCharacter_unique χ ((h.trans hqg).symm.trans ht)

def geometricFactor {H : Type} [Group H] (e : P.TraversalGroup ≃* H) (m : H)
    (hp : P.inCoordinates e m = .ofAdd 1) :
    P.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] Alexander.Carrier (P.withCoordinateMeridian e m hp) :=
  P.alexanderComparison.trans (Alexander.equivOfCharacterIso _ _ e (fun g =>
    congrArg P.traversalMarking.character (e.symm_apply_apply g)))

end EmbeddedSurfaces.Geometry.MeridianCover

namespace EmbeddedSurfaces.Geometry.Rim.Cutoff
open OAI.AlgebraicTopology.VanKampen RimIncidence Alexander
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
  {K : ClassicalKnot} {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
  (P : MeridianCover F.parametrization F.surface.orientation X.orientation)
  (Q : MeridianCover K.val o₁ o₃)
  (R : MeridianCover (c.replaceMap k) F.surface.orientation X.orientation)

local instance : PathConnectedSpace (c.outside k s.radius) := outsideConnected c s
local instance : PathConnectedSpace (SliceExterior k) := k.complement_pathConnected

def oldBaseChange : P.TraversalGroup ≃* OldGroup c s := P.atPoint (oldTorus c s (1,1))
def newBaseChange : R.TraversalGroup ≃* Loops (OpenComplement (c.replaceMap k)) (s.localPoint c).val :=
  R.atPoint (s.localPoint c).val

def sliceBaseChange (j : OpenComplement k.arc ≃ₜ OpenComplement K.val) :
    Q.TraversalGroup ≃* Loops (SliceExterior k) (s.normalCircle 1) :=
  (Q.atPoint (j (s.normalCircle 1))).trans (loopEquiv j.toHomotopyEquiv (s.normalCircle 1)).symm

/-- Actual geometric one-surgery splitting. The only peripheral hypotheses are
evaluations of the cover characters on the displayed chart loops. The group
presentation and the homology calculation are both conclusions of proofs. -/
def actualRimSplitting (j : OpenComplement k.arc ≃ₜ OpenComplement K.val)
    (ho : P.inCoordinates (oldBaseChange c s P) (oldMeridian c s) = .ofAdd 1)
    (hk : Q.inCoordinates (sliceBaseChange s Q j) (meridian s.normalCircle 1) = .ofAdd 1)
    (hn : R.inCoordinates (newBaseChange c s R) (newMeridian c s) = .ofAdd 1)
    (hz : P.inCoordinates (oldBaseChange c s P) (oldSlope c s) = 1) :
    R.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] P.AlexanderModule × Q.AlexanderModule := by
  let a := P.withCoordinateMeridian (oldBaseChange c s P) (oldMeridian c s) ho
  let b := Q.withCoordinateMeridian (sliceBaseChange s Q j) (meridian s.normalCircle 1) hk
  let hc : Commute a.meridian (oldSlope c s) := old_commute c s
  let t := Alexander.Rim.marking a b (oldSlope c s) hc
  let v := markedPresentation c s a b rfl rfl
  let e := (newBaseChange c s R).trans v
  let g := (newBaseChange c s R).symm (newMeridian c s)
  have hμ : e g = t.meridian := (congrArg v ((newBaseChange c s R).apply_symm_apply _)).trans
    (markedPresentation_meridian c s a b rfl rfl)
  have hχ := R.character_unique_at g hn (t.character.comp e.toMonoidHom)
    ((congrArg t.character hμ).trans t.positive)
  let iso := equivOfCharacterIso R.traversalMarking t e (DFunLike.congr_fun hχ)
  let p := P.geometricFactor (oldBaseChange c s P) (oldMeridian c s) ho
  let q := Q.geometricFactor (sliceBaseChange s Q j) (meridian s.normalCircle 1) hk
  exact R.alexanderComparison.trans (iso.trans
    ((Paper.rimAlexander a b (oldSlope c s) hc hz).trans (p.symm.prodCongr q.symm)))

/-- For a knot presented in punctured-sphere coordinates the complement
identification used by the calculation is the stereographic homeomorphism. -/
def presentedRimSplitting (p : StandardSphere 1) (L : Euclid 1 ≃L[ℝ] ℝ) (J : Euclid 3 ≃L[ℝ] Slice)
    (image_eq : Set.range k.arc = Set.range (puncturedKnot K p L J))
    (ho : P.inCoordinates (oldBaseChange c s P) (oldMeridian c s) = .ofAdd 1)
    (hk : Q.inCoordinates (sliceBaseChange s Q (presentedComplement k K p L J image_eq))
      (meridian s.normalCircle 1) = .ofAdd 1)
    (hn : R.inCoordinates (newBaseChange c s R) (newMeridian c s) = .ofAdd 1)
    (hz : P.inCoordinates (oldBaseChange c s P) (oldSlope c s) = 1) :
    R.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] P.AlexanderModule × Q.AlexanderModule :=
  actualRimSplitting c s P Q R (presentedComplement k K p L J image_eq) ho hk hn hz

/-- A global constant section aligned at any positive radius and having
derived image discharges the old slope's winding hypothesis. -/
def splittingOfAlignedSection (p : StandardSphere 1) (L : Euclid 1 ≃L[ℝ] ℝ) (J : Euclid 3 ≃L[ℝ] Slice)
    (image_eq : Set.range k.arc = Set.range (puncturedKnot K p L J))
    (ho : P.inCoordinates (oldBaseChange c s P) (oldMeridian c s) = .ofAdd 1)
    (hk : Q.inCoordinates (sliceBaseChange s Q (presentedComplement k K p L J image_eq))
      (meridian s.normalCircle 1) = .ofAdd 1)
    (hn : R.inCoordinates (newBaseChange c s R) (newMeridian c s) = .ofAdd 1)
    (ι : C(F.surface.carrier × PushOff.Circle, OpenComplement F.parametrization))
    (b : PushOff.Circle) (r : Set.Ioi (0:ℝ))
    (aligned : ∀ z, ι (coreCurve c z,b) = oldParallel c r z)
    (derived : ((PushOff.pushOff ι (coreCurve c 1) b).op).range ≤ commutator _) :
    R.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] P.AlexanderModule × Q.AlexanderModule :=
  presentedRimSplitting c s P Q R p L J image_eq ho hk hn
    (oldSlope_character_of_section c s ι b r aligned derived _)

end EmbeddedSurfaces.Geometry.Rim.Cutoff
