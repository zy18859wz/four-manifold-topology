import PolygonSphereRigidity
import SeedPathCriteria
import ActualRigidSphere

/-! Construct the actual sites on a rigid list first. The conditional
rigidity assertion refers to these very replacements and has no terminal
orientation, group, push-off, or label-stabilizer hypothesis. -/
noncomputable section
open Set Function Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000
namespace EmbeddedSurfaces.Geometry.Seed.FillTransport
open Rim Rim.History Labels RecognizedTower RimIncidence
variable {g : ℕ} (o : Orientation 2 (surface g)) {O : Orientation 4 (StandardSphere 4)}
local notation "Σ₀" => orientedSurface g o
local notation "S₄" => roundSphere 4 (by decide) O
variable (B : Embedded Σ₀ S₄) (u : surface g) (n : B.NormalizedAt u)
  (faith : Injective (B.push u)) (tf : IsMulTorsionFree (Exterior B u))
  (d : BasedCurve Σ₀ u)
  (clean : PowerTransport.Clean (Boundary.meridian B.tube.boundary u) (B.push u d.element))
  (reflects : CurveRecovery.reflectsCyclicConjugates (B.push u) d.element)

theorem site_labels (D : List (Band g)) (sites : Fin D.length→Site Σ₀)
    (core : ∀ i,AnnularCut.core (sites i).cylinder=(D.get i).core) :
    (List.finRange D.length).map (fun i=>(sites i).coreCurve.cls)=D.map (Band.label o) := by
  have h (i) : (sites i).coreCurve=(D.get i).param o := by
    cases a:(sites i).coreCurve with
    | mk va ea =>
      cases b:(D.get i).param o with
      | mk vb eb =>
        have eqn : va=vb := (congrArg ParamCurve.curve a).symm.trans ((core i).trans (congrArg ParamCurve.curve b))
        subst vb; rfl
  simp_rw [h]
  change (List.finRange D.length).map ((Band.label o) ∘ D.get)=_
  rw [←List.map_map,List.map_get_finRange]

theorem first_label {hg : 0<g} {head : Band g} (F : Family hg head) (tail : List (Band g)) :
    ((List.ofFn F.band ++ tail).map (Band.label o)).head?=some (head.label o) := by
  have len : 0<(List.ofFn F.band).length := by simp; omega
  rw [List.head?_map,List.head?_append,List.head?_eq_getElem?,List.getElem?_eq_getElem len]
  simpa only [first,List.getElem_ofFn,Option.some_or,Option.map_some,Option.some.injEq] using congrArg (Band.label o) F.first_chart

def OnRigidBands (o : Orientation 2 (surface g)) (B : Embedded (orientedSurface g o) (roundSphere 4 (by decide) O)) (hg : 3≤g) (head : Band g) : Prop :=
    ∃ (F : Family (show 0<g by omega) head) (tail : List (Band g)),
      let D:=List.ofFn F.band ++ tail
      let classes:=D.map (Band.label o)
      classes.Nodup ∧ classes.IsChain (MeetOnce (orientedSurface g o)) ∧ (∀ c∈classes,Nonseparating (orientedSurface g o) c) ∧
      stabilizer (orientedSurface g o) classes=⊥ ∧
      ∀ (k : ℕ→LongArc) (s : ∀ i,Cutoff (k i)) (T : ∀ i,FramedTube (s i)),
        ∃ (q : surface g) (A : Fin D.length→Site (orientedSurface g o)),
          (∀ i,(A i).knot=k i ∧ HEq (A i).cutoff (s i) ∧ HEq (A i).framed (KnotAbelianization.preferred (T i)) ∧
            AnnularCut.core (A i).cylinder=(D.get i).core ∧ q∉AnnularCut.removed (A i).cylinder (A i).cutoff.d) ∧
          (∀ j : ℕ,let Y:=B.perform ((List.ofFn A).take j)
            Injective (Y.push q) ∧ Y.NormalizedAt q ∧ (integralHomology 1).map (TopCat.ofHom Y.section)=0) ∧
          ∃ norm : B.NormalizedAt q, ∀ (cuts : ∀ i,CompactPage (A i)),
            (List.finRange D.length).IsChain (fun i j=>(cuts i).successor (A j)) →
            (∀ i,(A i).KnotFacts) → DistinctLabels (fun i=>(A i).groupLabel) →
            (∀ i,Absent (B.state q norm).toMarkedGroup (A i).groupLabel) → SimpleIsotopy (orientedSurface g o) →
            let Y:=B.perform (List.ofFn A)
            topExtendable Y.surfaceIn=⊥ ∧ smoothExtendable Y.surfaceIn =⊥


/-- Realize a rigid list on a specified physical seed and first band.
Only local compact cuts, ordinary simple-curve isotopy and knot conditions
remain in the implication for these actual final embeddings. -/
theorem assemble (B : Embedded Σ₀ S₄) (u : surface g) (n : B.NormalizedAt u)
    (faith : Injective (B.push u)) (tf : IsMulTorsionFree (Exterior B u)) (d : BasedCurve Σ₀ u)
    (clean : PowerTransport.Clean (Boundary.meridian B.tube.boundary u) (B.push u d.element))
    (reflects : CurveRecovery.reflectsCyclicConjugates (B.push u) d.element) (hg : 3≤g) (head : Band g) (conn : IsPathConnected (range head.core)ᶜ)
    (anch : d.cls=head.label o) (trans : PositiveTransitive o) (smooth : SmoothRepresentatives o)
    (tw : TwistAction Σ₀) (connected : DualGraphConnected Σ₀) (C : List (NonsepVertex Σ₀))
    (gen : tw.Generates C) (centerless : Subgroup.center (MappingClass Σ₀)=⊥) : OnRigidBands o B hg head := by
  obtain ⟨F,tail,nd,ch,ns,rig,stages⟩:=rigid_history o (by omega) head conn trans smooth tw connected C gen centerless B u faith n
  refine ⟨F,tail,nd,ch,ns,rig,?_⟩
  intro k s T
  obtain ⟨q,A,marks,st⟩:=stages k s T
  letI:=ChartedSpace.locallyPathConnectedSpace (Euclid 2) Σ₀.carrier
  letI : PathConnectedSpace Σ₀.carrier:=PathConnectedSpace.of_locallyPathConnectedSpace
  let p : Path q u:=PathConnectedSpace.somePath q u
  obtain ⟨norm,fq,tq,cq,rq⟩:=B.move_first p d n faith tf clean reflects
  refine ⟨q,A,marks,st,norm,?_⟩
  intro cuts compatible facts sep absent simple
  let D:=List.ofFn F.band ++ tail
  let order:=List.finRange D.length
  have same:=site_labels o D A (fun i=>(marks i).2.2.2.1)
  have headClass : ∀ i∈order.head?,(atStart p d).cls=(A i).coreCurve.cls := by
    intro i hi
    have v:=congrArg List.head? same
    rw [List.head?_map] at v
    have who : order.head?=some i:=hi
    change (order.head?.map _)=_ at v
    rw [who] at v
    have h := Option.some.inj (v.trans (first_label o F tail))
    exact anch.trans h.symm
  have ready:=B.sphere_polygon_bound norm fq tq (atStart p d) cq rq A facts (fun i=>(marks i).2.2.2.2)
    cuts order headClass compatible (List.nodup_finRange _) sep absent simple
  dsimp only at ready ⊢
  rw [List.ofFn_eq_map]
  exact ready.2.2 (same.symm ▸ rig)

end EmbeddedSurfaces.Geometry.Seed.FillTransport
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.assemble
