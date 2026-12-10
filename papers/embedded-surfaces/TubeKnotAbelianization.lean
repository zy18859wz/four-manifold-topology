import TubeCoverHomology
import EmbeddedSurfaces.Geometry.RimTubeOverlap
import EmbeddedSurfaces.Geometry.RimSuccessorCharacter

/-! A framed long knot has infinite cyclic abelianization, with the
positive circle in its actual normal disk as distinguished generator. -/
noncomputable section
open Set Topology Function ContinuousMap OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.KnotAbelianization
open RimIncidence Group.Abelianization
variable {k : LongArc} {s : Cutoff k} (T : FramedTube s)

private theorem circle_signed {Y : Type} [TopologicalSpace Y] (f : C(Circle,Y))
    (bij : Bijective (Group.Abelianization.map (onLoops f 1))) :
    ∃ e : Group.Abelianization (Loops Y (f 1)) ≃* Zc,
      e (of (meridian f 1))=.ofAdd 1 := by
  let i := MulEquiv.ofBijective (Group.Abelianization.map (onLoops f 1)) bij
  let a := (winding (1:Circle)).abelianizationCongr.trans Group.Abelianization.equivOfComm.symm
  refine ⟨i.symm.trans a,?_⟩
  let n := (winding (1:Circle)).symm (.ofAdd 1)
  change a (i.symm (i (of n)))=.ofAdd 1
  rw [MulEquiv.symm_apply_apply]
  exact (winding (1:Circle)).apply_symm_apply _

include T in
theorem end_signed :
    ∃ e : Group.Abelianization (Loops _ (FramedTube.endCircle s 1)) ≃* Zc,
      e (of (meridian (FramedTube.endCircle s) 1))=.ofAdd 1 := by
  rw [←TubeOverlap.on_circle T]
  apply circle_signed
  let f := TubeOverlap.circle T
  let i := ContinuousMap.inclusion (inter_subset_left : TubeOverlap.W T ⊆ TubeOverlap.U k)
  letI : PathConnectedSpace (TubeOverlap.U k) := k.complement_pathConnected
  letI := TubeOverlap.contractible T
  letI := TubeOverlap.connected T
  let E := MulEquiv.ofBijective (onLoops f 1) (TubeOverlap.circle_bijective T)
  have hi := TubeCover.ab_bijective k.closedEmbedding.isClosed_range.isOpen_compl T.tube.open_target (TubeOverlap.cover T) (f 1)
  have eqn : Group.Abelianization.map (onLoops (i.comp f) 1) =
      (Group.Abelianization.map (onLoops i (f 1))).comp (Group.Abelianization.map (onLoops f 1)) := by
    apply Group.Abelianization.hom_ext
    exact MonoidHom.ext (fun x => congrArg of (onLoops_comp f i 1 x))
  rw [eqn]
  exact hi.comp E.abelianizationCongr.bijective

def endEquiv : Group.Abelianization (Loops _ (FramedTube.endCircle s 1)) ≃* Zc :=
  (end_signed T).choose
def endCharacter : Loops _ (FramedTube.endCircle s 1) →* Zc := (endEquiv T).toMonoidHom.comp of
theorem end_positive : endCharacter T (meridian (FramedTube.endCircle s) 1)=.ofAdd 1 :=
  (end_signed T).choose_spec

def centerEquiv : Group.Abelianization (Loops _ (s.normalCircle 1)) ≃* Zc :=
  (Seed.BasedDiskGroup.toCenter s).symm.abelianizationCongr.trans (endEquiv T)
def centerCharacter : Loops _ (s.normalCircle 1) →* Zc := (centerEquiv T).toMonoidHom.comp of

theorem at_center (x : Loops _ (FramedTube.endCircle s 1)) :
    centerCharacter T (Seed.BasedDiskGroup.toCenter s x)=endCharacter T x := by
  change endCharacter T ((Seed.BasedDiskGroup.toCenter s).symm ((Seed.BasedDiskGroup.toCenter s) x))=_
  rw [MulEquiv.symm_apply_apply]

theorem center_positive : centerCharacter T (meridian s.normalCircle 1)=.ofAdd 1 := by
  rw [←Seed.BasedDiskGroup.toCenter_meridian,at_center,end_positive]

theorem unique_end (χ : Loops _ (FramedTube.endCircle s 1) →* Zc)
    (pos : χ (meridian (FramedTube.endCircle s) 1)=.ofAdd 1) : χ=endCharacter T :=
  PositiveAbelianization.unique_character
    (PositiveAbelianization.of_equiv (⟨endCharacter T,_,end_positive T⟩: Alexander.Marking _) (endEquiv T) (end_positive T)) χ pos

/-- The zero framing is now determined intrinsically in the actual knot complement. -/
def preferred := T.normalizedTube (endCharacter T)
abbrev longitude := (preferred T).constantLongitude 1

theorem longitude_null : centerCharacter T (Seed.BasedDiskGroup.toCenter s (longitude T))=1 :=
  (at_center T _).trans (T.normalized_longitude _ (end_positive T))

end EmbeddedSurfaces.Geometry.Rim.KnotAbelianization
#print axioms EmbeddedSurfaces.Geometry.Rim.KnotAbelianization.end_signed
#print axioms EmbeddedSurfaces.Geometry.Rim.KnotAbelianization.center_positive
#print axioms EmbeddedSurfaces.Geometry.Rim.KnotAbelianization.unique_end
#print axioms EmbeddedSurfaces.Geometry.Rim.KnotAbelianization.longitude_null
