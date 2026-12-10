import ArcMarkedEligible
import IntrinsicSpectrum

/-! Finite rigidity and marked spectra from local surface comparisons.
The surface data consist of a spanning path and the homotopy marking
of three paths in a polygon. They are independent of the surface exterior. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History
open RecognizedTower SurgerySpan LabelFreeLoops RimIncidence Labels
variable {S : ClosedOriented 2} {I : Type}
structure PageSite (labels : I→MarkedGroup.{0}) (knots : ∀ i,KnotDatum (labels i)) (q : S.carrier) where
  site : Site S
  outside : q∉AnnularCut.removed site.cylinder site.cutoff.d
  connected : IsPathConnected (range (AnnularCut.core site.cylinder))ᶜ
  arc : ArcMarked.Span site connected
  rank : ℕ
  positiveRank : rank≠0
  page : ArcMarked.Comparison site connected arc rank
  label : I
  sign : ℤˣ
  leaf : Loops _ (site.cutoff.normalCircle 1) ≃* (labels label).carrier
  positive : leaf (meridian site.cutoff.normalCircle 1)=(labels label).mark.meridian
  longitude : (leaf (Seed.BasedDiskGroup.toCenter site.cutoff (site.framed.constantLongitude 1)))⁻¹=
    (knots label).longitude^(sign:ℤ)

variable {labels : I→MarkedGroup.{0}} {knots : ∀ i,KnotDatum (labels i)} {q : S.carrier}
namespace PageSite
variable (P Q : PageSite labels knots q)

def marked : MarkedSite labels knots q :=
  ⟨P.site,P.page.intrinsic P.positiveRank P.page.essential,P.outside,P.label,P.sign,P.leaf,P.positive,P.longitude⟩

/-- An equality in the space of free loop classes, with an optional
reversal of one circle. No exterior group occurs in this condition. -/
def Next : Prop :=
  let c := ArcMarked.circuit P.site P.connected P.arc
  let v := (toPathClass ((winding (1:Circle)).symm (.ofAdd 1))).map (AnnularCut.core Q.site.cylinder)
  freeClass v=freeClass (toPathClass c) ∨ freeClass v=freeClass (toPathClass c⁻¹)

theorem linked (h : P.Next Q) : P.marked.Linked Q.marked :=
  ArcMarked.linked P.marked Q.marked P.arc rfl h

end PageSite

variable {X : ClosedOriented 4} (B : Embedded S X) (n : B.NormalizedAt q)
  (faith : Injective (B.push q)) (tf : IsMulTorsionFree (Exterior B q))
  (D : List (PageSite labels knots q)) (d : BasedCurve S q)
  (clean : PowerTransport.Clean (Boundary.meridian B.tube.boundary q) (B.push q d.element))
  (reflects : CurveRecovery.reflectsCyclicConjugates (B.push q) d.element)
  (first : ∀ P∈D.head?,d.cls=P.site.coreCurve.cls)
  (adj : D.IsChain PageSite.Next) (unique : (D.map PageSite.label).Nodup) (sep : DistinctLabels labels)

include first in
private theorem pageHead :
  ∀ M∈(D.map PageSite.marked).head?,d.cls=M.site.coreCurve.cls := by
  cases D with
  | nil => simp
  | cons P D =>
    intro M hm
    obtain rfl : P.marked=M := by simpa using hm
    exact first P (by simp)
include adj in
private theorem pageLinks : (D.map PageSite.marked).IsChain MarkedSite.Linked :=
  List.isChain_map_of_isChain PageSite.marked (fun a b h=>a.linked b h) adj

include faith tf clean reflects first adj unique sep in
theorem Embedded.page_spectrum :
    let Y:=B.perform (D.map PageSite.site)
    let N:=B.normalized_history q (D.map PageSite.site) n
    let G:=(Y.state q N).toMarkedGroup
    (∀ i,(D.map PageSite.label).getLast?=some i → ¬Absent G (labels i)) ∧
    (∀ i,i∉D.map PageSite.label → Absent (B.state q n).toMarkedGroup (labels i) → Absent G (labels i)) := by
  have key:=B.intrinsic_spectrum labels knots q n faith tf (D.map PageSite.marked) d clean reflects
    (pageHead D d first) (pageLinks D adj) (by simpa [List.map_map,Function.comp_def,PageSite.marked] using unique) sep
  simpa only [List.map_map, Function.comp_def,PageSite.marked] using key

include faith tf clean reflects first adj unique sep in
theorem Embedded.page_stabilizer (old : ∀ i,Absent (B.state q n).toMarkedGroup (labels i))
    (simple : SimpleIsotopy S) :
    let Y:=B.perform (D.map PageSite.site)
    (∃ k≠1,PositiveMeridianClasses.classes Y.surfaceIn (Y.section q)={k}) →
    let H:=stabilizer S (D.map fun P=>P.site.coreCurve.cls)
    topExtendable Y.surfaceIn≤H ∧ smoothExtendable Y.surfaceIn≤H ∧
      (H=⊥ → topExtendable Y.surfaceIn=⊥ ∧ smoothExtendable Y.surfaceIn=⊥) := by
  let L:=D.map PageSite.marked
  have h:=B.intrinsic_core_stabilizer n faith tf L d.element clean reflects
    (MarkedSite.head_class labels knots q L (pageHead D d first)) (pageLinks D adj)
    (by simpa [L,List.map_map,Function.comp_def,PageSite.marked] using unique) sep old simple
  have sites : L.map MarkedSite.site=D.map PageSite.site := by simp [L,List.map_map,Function.comp_def,PageSite.marked]
  dsimp only at h ⊢
  rw [sites] at h
  simpa only [L,List.map_map,Function.comp_def,PageSite.marked] using h

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.PageSite.linked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.page_spectrum
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.page_stabilizer
