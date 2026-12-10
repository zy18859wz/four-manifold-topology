import SignedCyclicCover
import RimHomology
import EmbeddedSurfaces.Geometry.SeedDiskMeridian

/-! Alexander modules for the first geometric disk surgery, computed directly
from the marked complement group, independently of a cover of the old seed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace EmbeddedSurfaces.Geometry.Seed.DiskMeridian
open Rim Rim.Cutoff RimIncidence OAI.AlgebraicTopology.VanKampen TauCeti.HurewiczOne

variable {g : ℕ} (i : Fin g) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
    {k : LongArc} (s : Cutoff k) {K : ClassicalKnot}
    {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
    (Q : MeridianCover K.val o₁ o₃)
    (j : OpenComplement k.arc ≃ₜ OpenComplement K.val)

private abbrev blockCoordinates := DiskChart.coordinates i p L o v

abbrev newMap : surface g → StandardSphere 4 := (blockCoordinates i p L o v).replaceMap k

variable (R : MeridianCover (newMap (k := k) i p L o v) o v)
local instance : PathConnectedSpace ((blockCoordinates i p L o v).outside k s.radius) := outsideConnected _ _
local instance : PathConnectedSpace (SliceExterior k) := k.complement_pathConnected

/-- The actual Laurent module of the first replacement equals that of the
represented classical knot. Only the new and knot covers are used. The sign
checks are one winding evaluation on each actual cover. -/
def moduleEquiv
    (hk : Q.inCoordinates (sliceBaseChange s Q j) (meridian s.normalCircle 1) = .ofAdd 1)
    (hn : R.inCoordinates (newBaseChange (blockCoordinates i p L o v) s R)
      (newMeridian (blockCoordinates i p L o v) s) = .ofAdd 1) :
    R.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] Q.AlexanderModule := by
  let c := blockCoordinates i p L o v
  let e := (newBaseChange c s R).trans (group i p L o v s)
  let m := meridian s.normalCircle 1
  let b := Q.withCoordinateMeridian (sliceBaseChange s Q j) m hk
  let a := (newBaseChange c s R).symm (newMeridian c s)
  have em : e a = m := (congrArg (group i p L o v s) ((newBaseChange c s R).apply_symm_apply _)).trans
    (group_newMeridian i p L o v s)
  have chars := R.character_unique_at a hn (b.character.comp e.toMonoidHom)
    ((congrArg b.character em).trans b.positive)
  exact (R.alexanderComparison.trans
    (Alexander.equivOfCharacterIso R.traversalMarking b e (DFunLike.congr_fun chars))).trans
    (Q.geometricFactor (sliceBaseChange s Q j) m hk).symm

/-- The first integral homology of the actual replacement complement can
also be determined without choosing either an old or a new cover. -/
def complementH1 : Homology 1 (OpenComplement ((blockCoordinates i p L o v).replaceMap k)) ≃ₗ[ℤ] ℤ := by
  let c := blockCoordinates i p L o v
  let b := (s.localPoint c).val
  let J := (group i p L o v s).trans (sliceBaseChange s Q j).symm
  let G := FundamentalGroup (OpenComplement (c.replaceMap k)) b
  let e : G ≃* FundamentalGroup (OpenComplement K.val) Q.basepoint :=
    (MulEquiv.inv' G).trans (J.trans (MulEquiv.inv' _).symm)
  let : PathConnectedSpace (OpenComplement (c.replaceMap k)) := Rim.surfaceComplement_pathConnected (c.replacement k)
  let : PathConnectedSpace (OpenComplement K.val) := Q.onto.pathConnectedSpace Q.covering.continuous
  let a := hurewiczHomologyAddEquiv (X := TopCat.of (OpenComplement (c.replaceMap k))) b
  let b' := hurewiczHomologyAddEquiv (X := TopCat.of (OpenComplement K.val)) Q.basepoint
  exact (a.symm.trans (e.abelianizationCongr.toAdditive.trans (b'.trans Q.baseH1.some.toAddEquiv.symm))).toIntLinearEquiv

private def character : FundamentalGroup (OpenComplement (newMap (k := k) i p L o v))
    (s.localPoint (blockCoordinates i p L o v)).val →* Multiplicative ℤ :=
  let G := FundamentalGroup (OpenComplement (newMap (k := k) i p L o v)) (s.localPoint (blockCoordinates i p L o v)).val
  let ψ := (Q.inCoordinates (sliceBaseChange s Q j)).comp (group i p L o v s).toMonoidHom
  (MulOpposite.opMulEquiv.symm.toMonoidHom.comp ψ.op).comp (MulEquiv.opOp G).toMonoidHom

/-- The signed kernel cover of the first replacement exists as soon as the
actual geometric overlap meridian has a positive chart representative. -/
def realizeCover (hk : Q.inCoordinates (sliceBaseChange s Q j) (meridian s.normalCircle 1) = .ofAdd 1)
    (m : Path (s.localPoint (blockCoordinates i p L o v)).val (s.localPoint (blockCoordinates i p L o v)).val)
    (pos : IsPositiveMeridian ((blockCoordinates i p L o v).replaceMap k) o v m.toContinuousMap)
    (mark : toLoop (.mk m) = newMeridian (blockCoordinates i p L o v) s) :
    MeridianCover (newMap (k := k) i p L o v) o v := by
  let c := blockCoordinates i p L o v
  let χ := character i p L o v s Q j
  have w : χ (FundamentalGroup.fromPath (.mk m)) = .ofAdd 1 := by
    change Q.inCoordinates (sliceBaseChange s Q j) (group i p L o v s (toLoop (.mk m))) = _
    rw [mark,group_newMeridian]; exact hk
  exact MeridianCover.ofSurfaceCharacter (c.replacement k) ⟨(complementH1 i p L o v s Q j).symm⟩ χ m pos w

private def move {X : Type} [TopologicalSpace X] {a b : X} (h : a=b) : Loops X a ≃* Loops X b := by
  cases h; exact MulEquiv.refl _

private theorem move_cast {X : Type} [TopologicalSpace X] {a b : X} (h : a=b) (m : Path b b) :
    move h (toLoop (.mk (m.cast h h))) = toLoop (.mk m) := by cases h; rfl

/-- The constructed cover itself has the prescribed Laurent module. Its sign
follows from the chosen positive chart, and requires no further calibration. -/
def realizedModule (hk : Q.inCoordinates (sliceBaseChange s Q j) (meridian s.normalCircle 1) = .ofAdd 1)
    (m : Path (s.localPoint (blockCoordinates i p L o v)).val (s.localPoint (blockCoordinates i p L o v)).val)
    (pos : IsPositiveMeridian (newMap (k := k) i p L o v) o v m.toContinuousMap)
    (mark : toLoop (.mk m) = newMeridian (blockCoordinates i p L o v) s) :
    (realizeCover i p L o v s Q j hk m pos mark).AlexanderModule ≃ₗ[LaurentPolynomial ℤ] Q.AlexanderModule := by
  let c := blockCoordinates i p L o v
  let U : TopologicalSpace.Opens (StandardSphere 4) := ⟨(Set.range (newMap (k := k) i p L o v))ᶜ,
    (isCompact_range (c.replacement k).embedded.isEmbedding.continuous).isClosed.isOpen_compl⟩
  let : ChartedSpace (Euclid 4) (OpenComplement (newMap (k := k) i p L o v)) := inferInstanceAs (ChartedSpace (Euclid 4) U)
  let := ChartedSpace.locallyPathConnectedSpace (Euclid 4) (OpenComplement (newMap (k := k) i p L o v))
  let := SignedCyclicCover.manifold_semilocally 4 (OpenComplement (newMap (k := k) i p L o v))
  let : PathConnectedSpace (OpenComplement (newMap (k := k) i p L o v)) := Rim.surfaceComplement_pathConnected (c.replacement k)
  let R := realizeCover i p L o v s Q j hk m pos mark
  have H (t : unitInterval) : R.meridianPath t = m t :=
    SignedCyclicCover.projection_lift (character i p L o v s Q j) m t
  have hb : R.basepoint = (s.localPoint (blockCoordinates i p L o v)).val := (H 0).trans m.source
  have hp : R.meridianPath = m.cast hb hb := Path.ext (funext H)
  let e := (move hb).trans (group i p L o v s)
  let b := Q.withCoordinateMeridian (sliceBaseChange s Q j) (meridian s.normalCircle 1) hk
  have hem : e R.traversalMarking.meridian = b.meridian := by
    change group i p L o v s (move hb (toLoop (.mk R.meridianPath))) = meridian s.normalCircle 1
    rw [hp,move_cast,mark,group_newMeridian]
  exact (R.alexanderComparison.trans (R.moduleEquivOfMeridianIso b e (hem ▸ IsConj.refl _))).trans
    (Q.geometricFactor (sliceBaseChange s Q j) (meridian s.normalCircle 1) hk).symm

end EmbeddedSurfaces.Geometry.Seed.DiskMeridian
