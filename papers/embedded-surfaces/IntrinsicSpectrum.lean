import IntrinsicCoreLabels
import EmbeddedSurfaces.Surface.LabelBasedIsotopy

/-! Presence and absence of a surgery label in the actual terminal
exterior. Neither comparison uses a terminal group isomorphism as input. -/
noncomputable section
open Function Set OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.RecognizedTower
variable {I P : Type} [Group P] {seed last : State.{0} P} {labels : I → MarkedGroup.{0}} {rec : List (I×P)}

theorem History.present_last (H : History seed labels last rec) {i : I}
    (finalLabel : (rec.map Prod.fst).getLast?=some i) : ¬Absent last.toMarkedGroup (labels i) := by
  cases H with
  | start => simp at finalLabel
  | add _ j d _ t =>
    have e : j=i := by simpa using finalLabel
    exact e ▸ t.present_after

theorem absent_congr {A B K : MarkedGroup.{0}} (e : A.carrier ≃* B.carrier)
    (meridian : e A.mark.meridian=B.mark.meridian) : Absent A K ↔ Absent B K := by
  constructor
  · intro h C u hr
    have mapped:=hr.map e.symm
    rw [←meridian,MulEquiv.symm_apply_apply] at mapped
    exact h _ _ mapped
  · intro h C u hr
    have mapped:=hr.map e; rw [meridian] at mapped
    exact h _ _ mapped
end EmbeddedSurfaces.RecognizedTower

namespace EmbeddedSurfaces.Geometry.Rim.History
open RecognizedTower SurgerySpan RimIncidence Labels
variable {S : ClosedOriented 2} {X : ClosedOriented 4} {I : Type}
variable (labels : I → MarkedGroup.{0}) (knots : ∀ i,KnotDatum (labels i)) (q : S.carrier)
    (B : Embedded S X) (n : B.NormalizedAt q)
    (faith : Injective (B.push q)) (tf : IsMulTorsionFree (Exterior B q))
    (L : List (MarkedSite labels knots q)) (d : BasedCurve S q)
    (clean : PowerTransport.Clean (Boundary.meridian B.tube.boundary q) (B.push q d.element))
    (reflection : CurveRecovery.reflectsCyclicConjugates (B.push q) d.element)
    (first : ∀ M∈L.head?,d.cls=M.site.coreCurve.cls)
    (linked : L.IsChain MarkedSite.Linked) (unique : (L.map MarkedSite.label).Nodup)

theorem MarkedSite.head_class {d : BasedCurve S q}
    (h : ∀ M∈L.head?,d.cls=M.site.coreCurve.cls) :
    ∀ e∈(L.map MarkedSite.entry).head?,IsConj d.element e.cut.curve ∨ IsConj d.element⁻¹ e.cut.curve := by
  cases L with
  | nil => simp
  | cons M rest =>
    intro e he
    have who : M.entry=e := by simpa using he
    subst e
    obtain ⟨a,ha,hv⟩:=M.based_core
    have same : d.cls=a.cls := (h M (by simp)).trans (congrArg ParamCurve.cls ha).symm
    simpa only [hv] using d.signed_of_same_class a same

include faith tf clean reflection first linked unique in
theorem Embedded.intrinsic_spectrum (distinct : DistinctLabels labels) :
    let Y:=B.perform (L.map MarkedSite.site)
    let N:=B.normalized_history q (L.map MarkedSite.site) n
    let G:=(Y.state q N).toMarkedGroup
    (∀ i,(L.map MarkedSite.label).getLast?=some i → ¬Absent G (labels i)) ∧
    (∀ i,i∉L.map MarkedSite.label → Absent (B.state q n).toMarkedGroup (labels i) → Absent G (labels i)) := by
  let entries:=L.map MarkedSite.entry
  let sites:=L.map MarkedSite.site
  let Y:=B.perform sites
  let N:=B.normalized_history q sites n
  have mat:=MarkedSite.head_class labels knots q L first
  have ready : ∀ e∈entries.head?,Ready labels (B.state_normalized q n faith tf) e := by
    intro e he
    exact (B.initial_of_signed_class q n faith tf e.cut d.element clean reflection (mat e he)).ready labels knots e rfl
  obtain ⟨G,⟨H⟩,_,J,mer,_⟩:=B.recognized_history labels knots q n faith tf sites entries
    (MarkedSite.cuts L B) ready (MarkedSite.follows L linked) ((MarkedSite.entry_labels L).symm ▸ unique)
  have records : (entries.map Entry.record).map Prod.fst=L.map MarkedSite.label := by
    rw [List.map_map]
    exact MarkedSite.entry_labels L
  have equ (i : I) := @absent_congr (Y.state q N).toMarkedGroup G.toMarkedGroup (labels i) J mer
  constructor
  · intro i final present
    exact H.present_last (records ▸ final) ((equ i).mp present)
  · intro i unused old
    exact (equ i).mpr (H.absent i (ProductRecognition.nonmetabelian_of_not_solvable (knots i).nonsolvable)
      distinct old (records ▸ unused))
end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.RecognizedTower.History.present_last
#print axioms EmbeddedSurfaces.Geometry.Rim.History.MarkedSite.head_class
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.intrinsic_spectrum
