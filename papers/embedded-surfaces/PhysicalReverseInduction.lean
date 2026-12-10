import SurgerySequence
import EmbeddedSurfaces.Geometry.RimSurgeryHistory
import EmbeddedSurfaces.Geometry.RimMeridianClass
import EmbeddedSurfaces.Geometry.PositiveMeridianClasses

/-! Apply algebraic reverse induction to extendable mapping classes in a
geometric history when its marked exterior is identified with the assembled
state. The root state is the actual exterior and section. No ambient homeomorphism
is required to align the tubes, and no terminal rigidity conclusion is an input. -/
noncomputable section
open Function Set OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Rim.History
open RimIncidence RecognizedTower SurgerySpan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X) (q : S.carrier)
    (norm : B.NormalizedAt q)
def Embedded.state : State (Loops S.carrier q) where
  carrier := Exterior B q
  mark := ⟨norm.choose.toMonoidHom.comp Group.Abelianization.of,Boundary.meridian B.tube.boundary q,norm.choose_spec.1⟩
  pushOff := B.push q

theorem Embedded.state_normalized (faith : Injective (B.push q)) (tf : IsMulTorsionFree (Exterior B q)) :
    Normalized (B.state q norm) := by
  refine ⟨faith,fun x => ?_,fun x => (MeridianClass.commutes B.tube.boundary q x).symm,tf⟩
  rw [←Group.Abelianization.ker_of]
  exact norm.choose_spec.2 x

variable {I : Type} (labels : I → MarkedGroup.{0})
    (sites : List (Site S)) (l : List (Entry I (Loops S.carrier q)))

/-- Every genuinely topologically extendable class fixes the designated
cyclic classes if the terminal marking and the positive-chart calibration
have been made. The theorem builds the algebraic history from cut entries
and compares it to the independently constructed geometric history. -/
theorem Embedded.recover_extendable (faith : Injective (B.push q)) (tf : IsMulTorsionFree (Exterior B q))
    (knots : ∀ i, KnotDatum (labels i))
    (first : ∀ e ∈ l.head?, Ready labels (B.state_normalized q norm faith tf) e)
    (chain : l.IsChain (fun e f => Follows e.cut f.cut)) (distinct : (l.map Entry.label).Nodup)
    (separate : DistinctLabels labels) (absent : ∀ i, Absent (B.state q norm).toMarkedGroup (labels i)) :
    ∃ z : State (Loops S.carrier q), Nonempty (RecognizedTower.History (B.state q norm) labels z (l.map Entry.record)) ∧
      let Y := B.perform sites
      ∀ J : Exterior Y q ≃* z.carrier, J (Boundary.meridian Y.tube.boundary q)=z.mark.meridian →
      (∀ u, J (Y.push q u)=z.pushOff u) →
      (∃ k ≠ 1, PositiveMeridianClasses.classes Y.surfaceIn (Y.section q)={k}) →
      ∀ m ∈ topExtendable Y.surfaceIn, ∃ f : positive S,
        QuotientGroup.mk' (isotopicToOne (positive S)) f=m ∧
        ∀ (δ : Arrow q (f.val q)), ∀ entry ∈ l, ∃ u : Loops S.carrier q,
          Based.equivalence f.val δ entry.cut.curve=MulAut.conj u entry.cut.curve ∨
          Based.equivalence f.val δ entry.cut.curve=MulAut.conj u entry.cut.curve⁻¹ := by
  obtain ⟨z,hist,recover⟩ := assemble_and_recover labels (B.state_normalized q norm faith tf)
    knots l first chain distinct separate absent
  refine ⟨z,hist,?_⟩
  intro Y
  intro J μ push singleton m hm
  obtain ⟨h,hc,equal⟩ := hm
  refine ⟨h.2,equal,fun δ => ?_⟩
  obtain ⟨χ,sign,null⟩ := B.normalized_history q sites norm
  have derived : (Boundary.sectionHom Y.tube.boundary q).range ≤ commutator _ := by
    rintro _ ⟨x,rfl⟩
    rw [←Group.Abelianization.ker_of]
    exact null x
  obtain ⟨a,hμ,hpush⟩ := PositiveMeridianClasses.normalized (F:=Y.surfaceIn) Y.tube q χ sign derived singleton h hc δ
  let Φ := Based.equivalence (ProductTube.exteriorAction (F:=Y.surfaceIn) h hc) a
  let g := (J.symm.trans Φ).trans J
  have keep : g z.mark.meridian=z.mark.meridian := by
    change J (Φ (J.symm z.mark.meridian))=_
    rw [←μ,J.symm_apply_apply,show Φ _=_ from hμ]
  have square (x : Loops S.carrier q) : g (z.pushOff x)=z.pushOff (Based.equivalence h.2.val δ x) := by
    change J (Φ (J.symm (z.pushOff x)))=_
    rw [←push,J.symm_apply_apply]
    exact (congrArg J (DFunLike.congr_fun hpush x)).trans (push _)
  exact recover _ g keep square

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.state_normalized
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.recover_extendable
