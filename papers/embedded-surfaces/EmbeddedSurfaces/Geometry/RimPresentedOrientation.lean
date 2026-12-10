import EmbeddedSurfaces.Geometry.RimKnotPresentation
import Mathlib.Topology.Order.IntermediateValue

/-! Recover the actual parameter change from equality of punctured images.
The sign of a presented axial coordinate can be tested on two ordered points. -/
noncomputable section
open Set Function Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.FramedPresentation
open OrientedCap
variable {K : ClassicalKnot} (P : FramedPresentation K)
local notation "d" => puncture P.puncturePoint P.sourceAxes
local notation "a" => puncture (K.val P.puncturePoint) P.ambientAxes

private def point (t : ℝ) : range K.val :=
  ⟨(a).symm (P.arc.arc t),(punctured_range K P.puncturePoint P.sourceAxes P.ambientAxes _).mp
    (P.image_eq ▸ mem_range_self t)⟩

private def lift (t : ℝ) := K.property.isEmbedding.toHomeomorph.symm (point P t)

private theorem over (t : ℝ) : K.val (lift P t)=(a).symm (P.arc.arc t) :=
  congrArg Subtype.val (K.property.isEmbedding.toHomeomorph.apply_symm_apply (point P t))

private theorem member (t : ℝ) : lift P t ∈ (d).source := by
  have h := (a).map_target (x:=P.arc.arc t) (by simp)
  rw [puncture_source] at h ⊢
  exact fun e => h ((over P t).symm.trans (congrArg K.val e))

def axialParameter (t : ℝ) : ℝ := d (lift P t)

theorem axial_continuous : Continuous (axialParameter P) := by
  have h : Continuous (point P) :=
    ((a).symm.continuousOn.comp_continuous P.arc.continuous (fun _ => by simp)).subtype_mk _
  exact (d).continuousOn.comp_continuous (K.property.isEmbedding.toHomeomorph.symm.continuous.comp h) (member P)

theorem axial_agrees (t : ℝ) :
    P.arc.arc t=puncturedKnot K P.puncturePoint P.sourceAxes P.ambientAxes (axialParameter P t) := by
  change _=a (K.val ((d).symm (d (lift P t))))
  rw [(d).left_inv (member P t), over, (a).right_inv (by simp)]

theorem axial_signed : StrictMono (axialParameter P) ∨ StrictAnti (axialParameter P) := by
  apply (axial_continuous P).strictMono_of_inj
  intro t u e
  apply P.arc.injective
  rw [axial_agrees P t, axial_agrees P u, e]

/-- Two sample points fix the orientation of the entire punctured parameter. -/
theorem axial_positive (h : axialParameter P 0 < axialParameter P 1) : StrictMono (axialParameter P) :=
  (axial_signed P).resolve_right (fun opp => h.asymm (opp zero_lt_one))

theorem cap_parameter {T : FramedTube P.cutoff} (b : Box T) (z : Circle) (hz : (z:ℂ).im≤0) :
    parameter b K P.puncturePoint P.sourceAxes P.ambientAxes P.image_eq z =
      (d).symm (axialParameter P (axial b z)) := by
  apply K.property.isEmbedding.injective
  rw [core_parameter]
  change ambient (K.val P.puncturePoint) P.ambientAxes (core b z)=_
  rw [core_lower b z hz]
  change (a).symm (P.arc.arc (axial b z))=K.val ((d).symm (d (lift P (axial b z))))
  rw [(d).left_inv (member P _),over]

end EmbeddedSurfaces.Geometry.Rim.FramedPresentation
#print axioms EmbeddedSurfaces.Geometry.Rim.FramedPresentation.axial_positive
#print axioms EmbeddedSurfaces.Geometry.Rim.FramedPresentation.cap_parameter
