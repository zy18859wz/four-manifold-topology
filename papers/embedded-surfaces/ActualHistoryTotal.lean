import ActualHistoryAlexander

/-! Positive Alexander module of an actual finite rim history calibrated by covers.
The constructors carry only geometric knots, signed covers, complement maps
and three degree evaluations per site. The product is accumulated in surgery order. -/
noncomputable section
open ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace EmbeddedSurfaces.Geometry.Rim.History
open Cutoff RimIncidence
variable {S : ClosedOriented 2} {X : ClosedOriented 4}

abbrev SignedCover (B : Embedded S X) := MeridianCover B.map S.orientation X.orientation
abbrev LaurentModules := ModuleCat.{0} (LaurentPolynomial ℤ)

local instance (B : Embedded S X) (A : Site S) : PathConnectedSpace ((B.block A).outside A.knot A.cutoff.radius) :=
  outsideConnected (B.block A) A.cutoff
local instance (A : Site S) : PathConnectedSpace (SliceExterior A.knot) := A.knot.complement_pathConnected

/-- The three tests compare deck generators at the actual old, slice,
and new van Kampen basepoints. -/
structure CoverStep (B : Embedded S X) (A : Site S) (P : SignedCover B) (R : SignedCover (B.next A)) where
  knot : ClassicalKnot
  sourceOrientation : Orientation 1 (StandardSphere 1)
  targetOrientation : Orientation 3 (StandardSphere 3)
  cover : MeridianCover knot.val sourceOrientation targetOrientation
  compare : OpenComplement A.knot.arc ≃ₜ OpenComplement knot.val
  oldDegree : P.inCoordinates (oldBaseChange (B.block A) A.cutoff P) (oldMeridian (B.block A) A.cutoff)=.ofAdd 1
  sliceDegree : cover.inCoordinates (sliceBaseChange A.cutoff cover compare) (meridian A.cutoff.normalCircle 1)=.ofAdd 1
  newDegree : R.inCoordinates (newBaseChange (B.block A) A.cutoff R) (newMeridian (B.block A) A.cutoff)=.ofAdd 1

/-- A succession of signed covers on the actual recursively replaced embeddings. -/
inductive CalibratedHistory (start : Embedded S X) (P₀ : SignedCover start) :
    (B : Embedded S X) → SignedCover B → LaurentModules → Type 1 where
  | initial : CalibratedHistory start P₀ start P₀ (ModuleCat.of _ P₀.AlexanderModule)
  | step {B : Embedded S X} {P : SignedCover B} {M : LaurentModules}
      (prev : CalibratedHistory start P₀ B P M) (A : Site S)
      (R : SignedCover (B.next A)) (comparison : CoverStep B A P R) :
      CalibratedHistory start P₀ (B.next A) R (ModuleCat.of _ (M × comparison.cover.AlexanderModule))

/-- Each geometric cover contributes exactly its positive integral Alexander
module to the product, alongside the original surface-cover summand. -/
theorem CalibratedHistory.splitting {start B : Embedded S X} {P₀ : SignedCover start}
    {P : SignedCover B} {M : LaurentModules} (hist : CalibratedHistory start P₀ B P M)
    (q : S.carrier) (norm : start.NormalizedAt q) :
    B.NormalizedAt q ∧ Nonempty (P.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] M) := by
  induction hist with
  | initial => exact ⟨norm,⟨LinearEquiv.refl _ _⟩⟩
  | @step C Q N prev A R data ih =>
    obtain ⟨n,⟨eqv⟩⟩ := ih
    let e := C.next_splitting A q n Q data.cover R data.compare data.oldDegree data.sliceDegree data.newDegree
    exact ⟨C.normalized_next A q n,⟨e.trans (eqv.prodCongr (LinearEquiv.refl _ _))⟩⟩
end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.CalibratedHistory.splitting
