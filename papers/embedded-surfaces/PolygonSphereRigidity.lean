import MeridianVIISpherePair
import PolygonSurgeryHistory

/-! Positive orientation of both members of an ambient pair suffices for
the actual subgroup bound throughout a normalized marked history in S⁴. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace EmbeddedSurfaces.Geometry.Rim.History
open Labels RimIncidence RecognizedTower SurgerySpan
variable {o : Orientation 4 (StandardSphere 4)} {S : ClosedOriented 2} {I : Type}
  {labels : I→MarkedGroup.{0}} {knots : ∀ i,KnotDatum (labels i)} {q : S.carrier}
  (B : Embedded S (roundSphere 4 (by decide) o)) (n : B.NormalizedAt q)
  (faith : Injective (B.push q)) (tf : IsMulTorsionFree (Exterior B q)) (d : BasedCurve S q)
  (clean : PowerTransport.Clean (Boundary.meridian B.tube.boundary q) (B.push q d.element))
  (reflects : CurveRecovery.reflectsCyclicConjugates (B.push q) d.element)

include faith tf clean reflects in
theorem Embedded.sphere_core_bound (L : List (MarkedSite labels knots q))
    (first : ∀ M∈L.head?,d.cls=M.site.coreCurve.cls) (adj : L.IsChain MarkedSite.Linked)
    (unique : (L.map MarkedSite.label).Nodup) (sep : DistinctLabels labels)
    (absent : ∀ i,Absent (B.state q n).toMarkedGroup (labels i)) (simple : SimpleIsotopy S) :
    let Y:=B.perform (L.map MarkedSite.site)
    let H:=stabilizer S (L.map fun M=>M.site.coreCurve.cls)
    topExtendable Y.surfaceIn≤H ∧ smoothExtendable Y.surfaceIn≤H := by
  intro Y H
  obtain ⟨χ,pos,null⟩:=B.normalized_history q (L.map MarkedSite.site) n
  have derived : (Boundary.sectionHom Y.tube.boundary q).range ≤ commutator _ := by
    rintro _ ⟨x,rfl⟩
    rw [←Group.Abelianization.ker_of]; exact null x
  have recovery:=B.intrinsic_recovery labels knots q n faith tf L d.element clean reflects
    (MarkedSite.head_class labels knots q L first) adj unique sep absent
  have top : topExtendable Y.surfaceIn≤H := by
    rintro _ ⟨h,hc,rfl⟩ _ hm
    obtain ⟨M,hM,rfl⟩:=List.mem_map.mp hm
    obtain ⟨v,ev,eqn⟩:=M.based_core
    have cl : v.cls=M.site.coreCurve.cls := congrArg ParamCurve.cls ev
    letI:=ChartedSpace.locallyPathConnectedSpace (Euclid 2) S.carrier
    letI : PathConnectedSpace S.carrier:=PathConnectedSpace.of_locallyPathConnectedSpace
    let δ : Arrow q (h.2.val q):=.mk (PathConnectedSpace.somePath q (h.2.val q))
    obtain ⟨a,mer,push⟩:=MeridianBoundary.normalized_sphere_pair o Y.surfaceIn Y.tube h hc q δ χ pos derived
    have hit:=recovery (Based.equivalence h.2.val δ) (Based.equivalence (ProductTube.exteriorAction h hc) a)
      mer (fun x=>DFunLike.congr_fun push x) M hM
    rw [←eqn] at hit
    rw [←cl]
    exact fixed_of_recovered simple v (cl ▸ M.core_nonseparating) h.2 δ hit
  exact ⟨top,(smoothExtendable_le_topExtendable _).trans top⟩

variable (sites : I→Site S) (facts : ∀ i,(sites i).KnotFacts) (away : ∀ i,q∉AnnularCut.removed (sites i).cylinder (sites i).cutoff.d)
  (cuts : ∀ i,CompactPage (sites i)) (order : List I)
  (first : ∀ i∈order.head?,d.cls=(sites i).coreCurve.cls)
  (adj : order.IsChain (fun i j=>(cuts i).successor (sites j))) (nd : order.Nodup)
  (sep : DistinctLabels (fun i=>(sites i).groupLabel))
  (absent : ∀ i,Absent (B.state q n).toMarkedGroup (sites i).groupLabel)
  (simple : SimpleIsotopy S)

include facts away cuts faith tf clean reflects first adj nd sep absent simple in
theorem Embedded.sphere_polygon_bound :
    let Y:=B.perform (order.map sites)
    let H:=stabilizer S (order.map fun i=>(sites i).coreCurve.cls)
    topExtendable Y.surfaceIn≤H ∧ smoothExtendable Y.surfaceIn≤H ∧
      (H=⊥ → topExtendable Y.surfaceIn=⊥ ∧ smoothExtendable Y.surfaceIn=⊥) := by
  let P (i:I):=(cuts i).model.physicalPage sites facts q i (away i) (cuts i).arc (cuts i).positiveGenus
  let M (i:I):=(P i).marked
  have f : ∀ v∈(order.map M).head?,d.cls=v.site.coreCurve.cls := by
    intro v hv
    cases hi : order.head? with
    | none => simp [List.head?_map,hi] at hv
    | some i =>
      obtain rfl : M i=v := by simpa [List.head?_map,hi] using hv
      exact first i (by simp [hi])
  have links : (order.map M).IsChain MarkedSite.Linked:=List.isChain_map_of_isChain M (fun i j h=>(P i).linked (P j) h) adj
  have lab : (order.map M).map MarkedSite.label=order := by simp [M,P,List.map_map,Function.comp_def,PageSite.marked,ArcMarked.CompactComparison.physicalPage]
  have sit : (order.map M).map MarkedSite.site=order.map sites := by simp [M,P,List.map_map,Function.comp_def,PageSite.marked,ArcMarked.CompactComparison.physicalPage]
  have cl : (order.map M).map (fun v=>v.site.coreCurve.cls)=order.map (fun i=>(sites i).coreCurve.cls) := by
    simp [M,P,List.map_map,Function.comp_def,PageSite.marked,ArcMarked.CompactComparison.physicalPage]
  have h:=B.sphere_core_bound n faith tf d clean reflects (order.map M) f links (lab.symm ▸ nd) sep absent simple
  dsimp only at h ⊢
  rw [sit,cl] at h
  exact ⟨h.1,h.2,fun trivial=>⟨le_bot_iff.mp (trivial ▸ h.1),le_bot_iff.mp (trivial ▸ h.2)⟩⟩

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.sphere_core_bound
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.sphere_polygon_bound
