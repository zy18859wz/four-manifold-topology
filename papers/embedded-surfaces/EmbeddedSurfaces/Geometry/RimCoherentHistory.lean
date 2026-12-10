import EmbeddedSurfaces.Geometry.RimCoherentSuccessor
import EmbeddedSurfaces.Geometry.RimHistoryHNN

/-! Finite smooth rim surgery with one coherent choice of outgoing angular
homotopy at every stage.  In particular the geometric tube used to construct
the next ambient block is the tube in that stage's signed meridian formula. -/
noncomputable section
open Function Set Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
namespace EmbeddedSurfaces.Geometry.Rim.History.CoherentHistory
open RimIncidence Cutoff NormalUpdate RoofStep Amalgam
variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X) (A : Site S)
local notation "c" => B.block A
local notation "s" => A.cutoff
local notation "D" => B.tube
local notation "T" => A.framed
local notation "h" => B.aligned A
local notation "choice" => Coherent.smooth c s D T h B.forward B.backward

/-- Carry the chosen smooth tube itself into the next marked embedding. -/
def successor : Embedded S X where
  map := (c).replaceMap A.knot
  smoothEmbedding := (c).replace_isSmoothEmbedding A.knot
  tube := (choice).choose
  forward := (choice).choose_spec.1
  backward := (choice).choose_spec.2.1

def comparison : (Coherent.boundary c s D T h).Homotopy (successor B A).tube.boundary :=
  (choice).choose_spec.2.2.some

private abbrev sectionComparison := Coherent.unitTrack c s D T h (successor B A).tube (comparison B A)

variable {q : S.carrier} (θ : Circle) (a : Path q (entry (B.block A) A.cutoff θ)) (hq : q∈access (B.block A) A.cutoff)

def mark :=
  (rebase ((switchPath c s D T h hq).trans ((sectionComparison B A).evalAt q))).trans (pushoutMark c s D h θ a)

theorem mark_section (w : Loops S.carrier q) :
    mark B A θ a hq ((successor B A).push q w) = normalMark c s D T h θ a hq ((B.next A).push q w) :=
  Coherent.marked_section c s D T h _ (comparison B A) θ a hq w

local notation "L" => oldEdge c s
local notation "R" => RimSurgery.knotEdge (meridian (s).normalCircle 1)

theorem mark_meridian (ha : ∀t,a t∈access c s) :
    mark B A θ a hq (Boundary.meridian (successor B A).tube.boundary q) = left L R (oldMeridian c s) ∧
    mark B A θ a hq (Boundary.meridian (successor B A).tube.boundary q) = right L R (meridian (s).normalCircle 1,1) := by
  have leaf := Coherent.marked c s D T h _ (comparison B A) θ a hq ha
  have edge : left L R (oldMeridian c s) = right L R (meridian (s).normalCircle 1,1) := by
    refine (edge_identification L R ((.ofAdd 1),1)).trans ?_
    apply congrArg (right L R)
    change ((meridian (s).normalCircle 1)^(1:ℤ),1)=_
    rw [zpow_one]
  exact ⟨leaf.trans edge.symm,leaf⟩

/-- Perform the chosen smooth steps in their given order. -/
def perform (B : Embedded S X) : List (Site S) → Embedded S X
  | [] => B
  | A::as => perform (successor B A) as

theorem append_site (l : List (Site S)) : perform B (l++[A])=successor (perform B l) A := by
  induction l generalizing B with
  | nil => rfl
  | cons site l ih => exact ih (successor B site)

/-- Both literal meridians, both signed slope identifications and the marked
HNN insertion for the actual prefix and its actual next smooth step. -/
theorem history_hnn (l : List (Site S)) (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)
    (essential : Injective (onLoops (AnnularCut.core A.cylinder) 1)) :
    let Z := perform B l
    let chart := Z.block A
    let align := Z.aligned A
    let emb := AnnularCutTraversal.embedding chart
    let wide := AnnularCut.thick_connected A.cylinder emb (s).d (s).hd.le conn
    let q := (AnnularCutTraversal.diagram chart s wide).basepoint
    let oldEdgeMap := oldEdge chart s
    let knotEdgeMap := RimSurgery.knotEdge (meridian (s).normalCircle 1)
    perform B (l++[A])=successor Z A ∧
    ∃ (lead : Path q (entry chart s 1)) (hq : q∈access chart s),
      (∀t,lead t∈range A.cylinder) ∧ (∀t,lead t∈access chart s) ∧
      mark Z A 1 lead hq (Boundary.meridian (successor Z A).tube.boundary q) = left oldEdgeMap knotEdgeMap (oldMeridian chart s) ∧
      mark Z A 1 lead hq (Boundary.meridian (successor Z A).tube.boundary q) = right oldEdgeMap knotEdgeMap (meridian (s).normalCircle 1,1) ∧
      sourceSlope chart s («q»:=q) 1 lead=AnnularCut.positiveCore A.cylinder emb (s).d (s).hd.le wide essential ∧
      (oldMark chart s Z.tube align 1 lead).symm (Z.push q (AnnularCut.positiveCore A.cylinder emb (s).d (s).hd.le wide essential))=oldSlope chart s ∧
      AnnularInsertion A.cylinder emb (s).d (s).hd.le wide essential
        ((left oldEdgeMap knotEdgeMap).comp ((oldMark chart s Z.tube align 1 lead).symm.toMonoidHom.comp (Z.push q)))
        ((mark Z A 1 lead hq).toMonoidHom.comp ((successor Z A).push q))
        (right oldEdgeMap knotEdgeMap (Seed.BasedDiskGroup.toCenter s ((T).constantLongitude 1),1))⁻¹ := by
  let Z := perform B l
  obtain ⟨lead,hq,inside,ha,src,sl,ins⟩ := section_hnn_positive_access (Z.block A) s Z.tube T (Z.aligned A) conn essential
  obtain ⟨old,knot⟩ := mark_meridian Z A 1 lead hq ha
  refine ⟨append_site B A l,lead,hq,inside,ha,old,knot,src,sl,?_⟩
  let q := (AnnularCutTraversal.diagram (Z.block A) s
    (AnnularCut.thick_connected A.cylinder (AnnularCutTraversal.embedding (Z.block A)) (s).d (s).hd.le conn)).basepoint
  have eqn : (mark Z A 1 lead hq).toMonoidHom.comp ((successor Z A).push q) =
      (normalMark (Z.block A) s Z.tube T (Z.aligned A) 1 lead hq).toMonoidHom.comp ((Z.next A).push q) :=
    MonoidHom.ext (mark_section Z A 1 lead hq)
  exact eqn.symm ▸ ins

private def transfer (q : S.carrier) : Exterior (successor B A) q ≃* Exterior (B.next A) q :=
  (rebase ((sectionComparison B A).evalAt q)).trans (rebase ((nextHomotopy c s D T h).evalAt q)).symm

private theorem homotopy_at {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {f g : C(Y,Z)} (H : f.Homotopy g) (q : Y) (w : Loops Y q) :
    rebase (H.evalAt q) (onLoops g q w) = onLoops f q w := by
  have e := Based.homotopy H q (.mk (H.evalAt q)) w
  simp only [Path.Homotopic.Quotient.trans_symm,Based.based_refl] at e
  exact e.symm

private theorem transfer_push (q : S.carrier) (w : Loops S.carrier q) :
    transfer B A q ((successor B A).push q w) = (B.next A).push q w := by
  apply (rebase ((nextHomotopy c s D T h).evalAt q)).injective
  change (rebase _) ((rebase _).symm (_)) = _
  rw [MulEquiv.apply_symm_apply]
  exact (homotopy_at (sectionComparison B A) q w).trans (homotopy_at (nextHomotopy c s D T h) q w).symm

/-- Collapse from the actual terminal complement to the incoming complement. -/
def collapse (B : Embedded S X) (q : S.carrier) : (as : List (Site S)) → Exterior (perform B as) q →* Exterior B q
  | [] => MonoidHom.id _
  | a::as => ((B.collapse a q).comp (transfer B a q).toMonoidHom).comp (collapse (successor B a) q as)

theorem collapse_push (q : S.carrier) (as : List (Site S)) (x : Loops S.carrier q) :
    collapse B q as ((perform B as).push q x)=B.push q x := by
  induction as generalizing B with
  | nil => rfl
  | cons a as ih =>
    change B.collapse a q (transfer B a q (collapse (successor B a) q as ((perform (successor B a) as).push q x)))=_
    rw [ih,transfer_push,Embedded.collapse_push]

theorem faithful (q : S.carrier) (as : List (Site S)) (inj : Injective (B.push q)) :
    Injective ((perform B as).push q) := by
  intro x y eqn
  exact inj ((collapse_push B q as x).symm.trans ((congrArg (collapse B q as) eqn).trans (collapse_push B q as y)))

private theorem bank_normalized (inp : B.NormalizedAt (entry c s 1)) : (successor B A).NormalizedAt (entry c s 1) := by
  let q := entry c s 1
  let a := Path.refl q
  let hq := entry_access c s
  let n := normalMark c s D T h 1 a hq
  let m := mark B A 1 a hq
  obtain ⟨η,pos,null⟩ := B.normalized_next A q inp
  let e := m.trans n.symm
  let ψ := (η.toMonoidHom.comp Group.Abelianization.of).comp n.symm.toMonoidHom
  have newMer := (mark_meridian B A 1 a hq (fun _ => hq)).2
  have oldMer := VerticalMeridian.successor_fiber c s D T h 1 a hq ψ
  refine ⟨e.abelianizationCongr.trans η,?_,fun w => ?_⟩
  · change ψ (mark B A 1 a hq (Boundary.meridian (successor B A).tube.boundary q))=_
    rw [newMer,←oldMer]
    change η (Group.Abelianization.of (n.symm (n (Boundary.meridian (B.next A).tube.boundary q))))=_
    rwa [MulEquiv.symm_apply_apply]
  · apply e.abelianizationCongr.injective
    change Group.Abelianization.of (n.symm (mark B A 1 a hq ((successor B A).push q w)))=_
    rw [mark_section]
    change Group.Abelianization.of (n.symm (n ((B.next A).push q w)))=_
    rw [MulEquiv.symm_apply_apply]
    exact (null w).trans (map_one _).symm

theorem normalized_step (q : S.carrier) (inp : B.NormalizedAt q) : (successor B A).NormalizedAt q := by
  let := ChartedSpace.locallyPathConnectedSpace (Euclid 2) S.carrier
  let : PathConnectedSpace S.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  let p := PathConnectedSpace.somePath q (entry c s 1)
  exact (successor B A).normalized_rebase p.symm (bank_normalized B A (B.normalized_rebase p inp))

theorem normalized (q : S.carrier) (as : List (Site S)) (inp : B.NormalizedAt q) :
    (perform B as).NormalizedAt q := by
  induction as generalizing B with
  | nil => exact inp
  | cons a as ih => exact ih (successor B a) (normalized_step B a q inp)

end EmbeddedSurfaces.Geometry.Rim.History.CoherentHistory
#print axioms EmbeddedSurfaces.Geometry.Rim.History.CoherentHistory.history_hnn
#print axioms EmbeddedSurfaces.Geometry.Rim.History.CoherentHistory.collapse_push
#print axioms EmbeddedSurfaces.Geometry.Rim.History.CoherentHistory.faithful
#print axioms EmbeddedSurfaces.Geometry.Rim.History.CoherentHistory.normalized
