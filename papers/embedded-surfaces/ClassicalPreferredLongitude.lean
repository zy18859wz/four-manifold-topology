import TubeKnotAbelianization
import EmbeddedSurfaces.Geometry.RimPresentedOrientation

/-! Compute the signed character on the closed knot's own open complement
and its values on both peripheral classes with their common basepoint track. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.FramedPresentation
open OrientedCap RimIncidence FramedTube
variable {K : ClassicalKnot} (P : FramedPresentation K)
local notation "E" => presentedComplement P.arc K P.puncturePoint P.sourceAxes P.ambientAxes P.image_eq
local notation "x" => endCircle P.cutoff 1
local notation "i" => (loopEquiv (E).toHomotopyEquiv x)

def closedCharacter : Loops (OpenComplement K.val) ((E) x) →* Zc :=
  (KnotAbelianization.endCharacter P.tube).comp (i).symm.toMonoidHom

theorem closed_pullback (v : Loops (OpenComplement P.arc.arc) x) :
    closedCharacter P (onLoops (E : C(OpenComplement P.arc.arc,OpenComplement K.val)) x v)=
    KnotAbelianization.endCharacter P.tube v := by
  change KnotAbelianization.endCharacter P.tube ((i).symm ((i) v))=_
  rw [MulEquiv.symm_apply_apply]

theorem closed_unique (η : Loops (OpenComplement K.val) ((E) x) →* Zc)
    (pos : η ((i) (meridian (endCircle P.cutoff) 1))=.ofAdd 1) :
    η=closedCharacter P := by
  have e := KnotAbelianization.unique_end P.tube (η.comp (i).toMonoidHom) pos
  ext v
  obtain ⟨u,rfl⟩ := (i).surjective v
  exact (DFunLike.congr_fun e u).trans (closed_pullback P u).symm

/-- In the actual S³ complement these are respectively the zero-linking,
once-longitudinal parallel and the positive fiber. No input integral
character is required. The sign is relative to the framed presentation. -/
theorem closed_peripheral :
    let N := KnotAbelianization.preferred P.tube
    ∃ b : Box N, let r : Width P.cutoff := ⟨b.R,b.large.le⟩
      let t := torus b K P.puncturePoint P.sourceAxes P.ambientAxes P.image_eq
      let h := (track N r 1).map (E).continuous
      IsEmbedding t ∧ (∀ z w, coordinate b K P.puncturePoint P.ambientAxes
        (onSolid b K P.puncturePoint P.sourceAxes P.ambientAxes P.image_eq z w)=z) ∧
      closedCharacter P (RoofStep.rebase h (onLoops t (1,1) parallelClass))=1 ∧
      closedCharacter P (RoofStep.rebase h (onLoops t (1,1) normalClass))=.ofAdd 1 := by
  intro N
  obtain ⟨b⟩ := exists_box N
  refine ⟨b,torus_embedding b K P.puncturePoint P.sourceAxes P.ambientAxes P.image_eq,
    degree_one b K P.puncturePoint P.sourceAxes P.ambientAxes P.image_eq,?_⟩
  let t := torus b K P.puncturePoint P.sourceAxes P.ambientAxes P.image_eq
  let h := (track N ⟨b.R,b.large.le⟩ 1).map (E).continuous
  let mrk := marked b K P.puncturePoint P.sourceAxes P.ambientAxes P.image_eq
  constructor
  · have eqn := (congrArg (RoofStep.rebase h) (torus_generators t).1).trans mrk.1
    exact (congrArg (closedCharacter P) eqn).trans ((closed_pullback P _).trans
      (P.tube.normalized_longitude _ (KnotAbelianization.end_positive P.tube)))
  · have eqn := (congrArg (RoofStep.rebase h) (torus_generators t).2).trans mrk.2
    exact (congrArg (closedCharacter P) eqn).trans ((closed_pullback P _).trans (KnotAbelianization.end_positive P.tube))

end EmbeddedSurfaces.Geometry.Rim.FramedPresentation
#print axioms EmbeddedSurfaces.Geometry.Rim.FramedPresentation.closed_unique
#print axioms EmbeddedSurfaces.Geometry.Rim.FramedPresentation.closed_peripheral
