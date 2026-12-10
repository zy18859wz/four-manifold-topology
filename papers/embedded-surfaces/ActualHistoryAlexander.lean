import ActualFramedHistory
import RimHomology

/-! Positive-cover surgery splitting at every geometric prefix. Only the
three oriented meridian evaluations are supplied. No slope evaluation or
choice of a homomorphism on the old cut is an input. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History
open Cutoff RimIncidence NormalUpdate
variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X) (A : Site S)

private def entryPoint := entry (B.block A) A.cutoff 1

/-- The old slope is zero for every abelian character, at any stage with
a normalized tube. This holds in the actual van Kampen basepoint. -/
theorem Embedded.slope_null (q : S.carrier) (norm : B.NormalizedAt q)
    {G : Type*} [CommGroup G] (χ : OldGroup (B.block A) A.cutoff →* G) :
    χ (oldSlope (B.block A) A.cutoff)=1 := by
  let c := B.block A
  let s := A.cutoff
  let p := entryPoint B A
  let γ := Path.refl p
  let m := oldMark c s B.tube (B.aligned A) 1 γ
  have eqn : m (oldSlope c s)=B.push p (sourceSlope c s 1 γ) := pushes_slope c s B.tube (B.aligned A) 1 γ
  letI := ChartedSpace.locallyPathConnectedSpace (Euclid 2) S.carrier
  letI : PathConnectedSpace S.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨_,_,null⟩ := B.normalized_rebase (PathConnectedSpace.somePath q p) norm
  let f := χ.comp m.symm.toMonoidHom
  have hd := congrArg (Group.Abelianization.lift f) (null (sourceSlope c s 1 γ))
  rw [map_one] at hd
  change χ (m.symm (B.push p _))=1 at hd
  rwa [←eqn,MulEquiv.symm_apply_apply] at hd

variable (q : S.carrier) (norm : B.NormalizedAt q)
variable {K : ClassicalKnot} {v : Orientation 1 (StandardSphere 1)} {w : Orientation 3 (StandardSphere 3)}
  (P : MeridianCover B.map S.orientation X.orientation)
  (Q : MeridianCover K.val v w)
  (R : MeridianCover (B.next A).map S.orientation X.orientation)
local instance : PathConnectedSpace ((B.block A).outside A.knot A.cutoff.radius) := outsideConnected (B.block A) A.cutoff
local instance : PathConnectedSpace (SliceExterior A.knot) := A.knot.complement_pathConnected

/-- The signed geometric Alexander modules of a normalized framed surface and
its successor split, with no winding test on the old slope. -/
def Embedded.next_splitting (j : OpenComplement A.knot.arc ≃ₜ OpenComplement K.val)
    (ho : P.inCoordinates (oldBaseChange (B.block A) A.cutoff P) (oldMeridian (B.block A) A.cutoff)=.ofAdd 1)
    (hk : Q.inCoordinates (sliceBaseChange A.cutoff Q j) (meridian A.cutoff.normalCircle 1)=.ofAdd 1)
    (hn : R.inCoordinates (newBaseChange (B.block A) A.cutoff R) (newMeridian (B.block A) A.cutoff)=.ofAdd 1) :
    R.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] P.AlexanderModule × Q.AlexanderModule :=
  actualRimSplitting (B.block A) A.cutoff P Q R j ho hk hn (B.slope_null A q norm _)

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.slope_null
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.next_splitting
