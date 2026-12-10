import PhysicalLabelDifference
import OrdinarySphereHistory

/-! Tests for a foreign label on a physical list. The indexing of another
history and its meridian convention need not agree with those of this list. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History
open Labels ArcMarked RecognizedTower SurgerySpan RimIncidence
variable {X : ClosedOriented 4} {S : ClosedOriented 2} {I : Type} {q : S.carrier}
variable (B : Embedded S X) (norm : B.NormalizedAt q) (faith : Injective (B.push q))
  (tf : IsMulTorsionFree (Exterior B q)) (d : BasedCurve S q)
  (clean : PowerTransport.Clean (Boundary.meridian B.tube.boundary q) (B.push q d.element))
  (reflects : CurveRecovery.reflectsCyclicConjugates (B.push q) d.element)
  (sites : I→Site S) (facts : ∀i,(sites i).KnotFacts)
  (away : ∀i,q∉AnnularCut.removed (sites i).cylinder (sites i).cutoff.d)
  (cuts : ∀i,CompactPage (sites i)) (order : List I)
  (first : ∀i∈order.head?,d.cls=(sites i).coreCurve.cls)
  (adj : order.IsChain (fun i j=>(cuts i).successor (sites j))) (nd : order.Nodup)

include faith tf clean reflects facts away cuts first adj nd in
theorem Embedded.polygon_excludes (K : MarkedGroup.{0}) (nm : ∃ x y : commutator K.carrier, ¬Commute x y)
    (old : Absent (B.state q norm).toMarkedGroup K)
    (disjoint : ∀i∈order,¬Nonempty ((sites i).groupLabel.carrier ≃* K.carrier)) :
    let Y:=B.perform (order.map sites)
    Absent (Y.state q (B.normalized_history q (order.map sites) norm)).toMarkedGroup K := by
  let P (i:I):=(cuts i).model.physicalPage sites facts q i (away i) (cuts i).arc (cuts i).positiveGenus
  let M (i:I):=(P i).marked
  have f : ∀ v∈(order.map M).head?,d.cls=v.site.coreCurve.cls := by
    intro v hv
    cases hi : order.head? with
    | none => simp [List.head?_map,hi] at hv
    | some i =>
      obtain rfl : M i=v := by simpa [List.head?_map,hi] using hv
      exact first i (by simp [hi])
  have links : (order.map M).IsChain MarkedSite.Linked :=
    List.isChain_map_of_isChain M (fun i j h=>(P i).linked (P j) h) adj
  have lab : (order.map M).map MarkedSite.label=order := by
    simp [M,P,List.map_map,Function.comp_def,PageSite.marked,CompactComparison.physicalPage]
  have sit : (order.map M).map MarkedSite.site=order.map sites := by
    simp [M,P,List.map_map,Function.comp_def,PageSite.marked,CompactComparison.physicalPage]
  have h:=B.foreign_label norm faith tf (order.map M) d clean reflects f links (lab.symm ▸ nd) K nm old (by
    intro N hN
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hN
    rintro ⟨e,_⟩
    exact disjoint i hi ⟨e⟩)
  dsimp only at h ⊢
  rwa [sit] at h

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.polygon_excludes
