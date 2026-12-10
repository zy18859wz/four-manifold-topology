import SurgeryKnotLabels

/-! The original surface, local compact polygons and the actual long knots
determine the entire exterior history. Every peripheral homomorphism and
cut-group basis used by reverse induction is derived internally. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History
open Labels LabelFreeLoops RecognizedTower RimIncidence ArcMarked
variable {S : ClosedOriented 2} {X : ClosedOriented 4} {I : Type}

structure CompactPage (A : Site S) where
  arc : Path (bank A false) (bank A true)
  genus : ℕ
  positiveGenus : genus≠0
  model : CompactComparison A arc genus

def CompactPage.successor {A : Site S} (C : CompactPage A) (N : Site S) : Prop :=
  let conn:=connected_of_compact C.model.map
  let c:=circuit A conn (openSpan A conn C.arc)
  let v:=(toPathClass ((winding (1:Circle)).symm (.ofAdd 1))).map (AnnularCut.core N.cylinder)
  freeClass v=freeClass (toPathClass c) ∨ freeClass v=freeClass (toPathClass c⁻¹)

variable (sites : I→Site S) (facts : ∀ i,(sites i).KnotFacts) (q : S.carrier)
  (away : ∀ i,q∉AnnularCut.removed (sites i).cylinder (sites i).cutoff.d)
  (cuts : ∀ i,CompactPage (sites i))
  (B : Embedded S X) (n : B.NormalizedAt q) (faith : Injective (B.push q))
  (tf : IsMulTorsionFree (Exterior B q)) (order : List I) (d : BasedCurve S q)
  (clean : PowerTransport.Clean (Boundary.meridian B.tube.boundary q) (B.push q d.element))
  (reflects : CurveRecovery.reflectsCyclicConjugates (B.push q) d.element)
  (first : ∀ i∈order.head?,d.cls=(sites i).coreCurve.cls)
  (adj : order.IsChain (fun i j=>(cuts i).successor (sites j))) (nd : order.Nodup)
  (distinct : DistinctLabels (fun i=>(sites i).groupLabel))

include facts away cuts faith tf clean reflects first adj nd distinct in
theorem Embedded.polygon_history :
    let Y:=B.perform (order.map sites)
    let N:=B.normalized_history q (order.map sites) n
    let G:=(Y.state q N).toMarkedGroup
    (∀ i,order.getLast?=some i → ¬Absent G (sites i).groupLabel) ∧
    (∀ i,i∉order → Absent (B.state q n).toMarkedGroup (sites i).groupLabel → Absent G (sites i).groupLabel) ∧
    ((∀ i,Absent (B.state q n).toMarkedGroup (sites i).groupLabel) → SimpleIsotopy S →
      (∃ k≠1,PositiveMeridianClasses.classes Y.surfaceIn (Y.section q)={k}) →
      let H:=stabilizer S (order.map fun i=>(sites i).coreCurve.cls)
      topExtendable Y.surfaceIn≤H ∧ smoothExtendable Y.surfaceIn≤H ∧
      (H=⊥ → topExtendable Y.surfaceIn=⊥ ∧ smoothExtendable Y.surfaceIn=⊥)) := by
  let P (i:I):=(cuts i).model.physicalPage sites facts q i (away i) (cuts i).arc (cuts i).positiveGenus
  have init : ∀ v∈(order.map P).head?,d.cls=v.site.coreCurve.cls := by
    intro v hv
    cases hi : order.head? with
    | none => simp [List.head?_map,hi] at hv
    | some i =>
      obtain rfl : P i=v := by simpa [List.head?_map,hi] using hv
      exact first i (by simp [hi])
  have links : (order.map P).IsChain PageSite.Next:=List.isChain_map_of_isChain P (fun i j h=>h) adj
  have lab : (order.map P).map PageSite.label=order := by simp [P,List.map_map,Function.comp_def,CompactComparison.physicalPage]
  have sit : (order.map P).map PageSite.site=order.map sites := by simp [P,List.map_map,Function.comp_def,CompactComparison.physicalPage]
  have cl : (order.map P).map (fun v=>v.site.coreCurve.cls)=order.map (fun i=>(sites i).coreCurve.cls) := by
    simp [P,List.map_map,Function.comp_def,CompactComparison.physicalPage]
  have spec:=B.page_spectrum n faith tf (order.map P) d clean reflects init links (lab.symm ▸ nd) distinct
  dsimp only at spec ⊢
  rw [sit,lab] at spec
  refine ⟨spec.1,spec.2,?_⟩
  intro absent simple
  have result:=B.page_stabilizer n faith tf (order.map P) d clean reflects init links (lab.symm ▸ nd) distinct absent simple
  dsimp only at result
  rwa [sit,cl] at result

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.polygon_history
