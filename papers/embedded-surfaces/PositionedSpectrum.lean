import PolygonForeignLabel
import ForeignSphereRigidity

/-! Signed spectrum and both subgroup calculations on the same embedding. -/
noncomputable section
open Set Function Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
namespace EmbeddedSurfaces.Geometry.Seed.FillTransport
open Rim Rim.History RimIncidence Labels RecognizedTower RoofStep
variable {g : ℕ} (hg : 3≤g)
local notation "pos" => (show 0<g by omega)
local notation "ori" => integralOrientation g pos
local notation "Σ₀" => closedSurface g pos
local notation "S₄" => roundSphere 4 (Nat.zero_lt_succ 3) fourSphereOrientation

def TerminalTests {S : ClosedOriented 2} {X : ClosedOriented 4} {N : ℕ}
    (B : Embedded S X) (q : S.carrier) (A : Fin N→Site S) (norm : B.NormalizedAt q) (V : Type) [Group V] : Prop :=
  let Y:=B.perform (List.ofFn A)
  let n:=B.normalized_history q (List.ofFn A) norm
  let G:=(Y.state q n).toMarkedGroup
  Injective (Y.push q) ∧ ((∀i,(A i).KnotFacts) → DistinctLabels (fun i=>(A i).groupLabel) →
    (∀i,¬∃ f : V→*(A i).groupLabel.carrier,Injective f) →
    topExtendable Y.surfaceIn=⊥ ∧ smoothExtendable Y.surfaceIn=⊥ ∧
    (∃i,¬Absent G (A i).groupLabel) ∧
    ∀ K : MarkedGroup.{0},(∃ x y : commutator K.carrier, ¬Commute x y) →
      (¬∃ f : V→*K.carrier,Injective f) → (∀i,¬Nonempty ((A i).groupLabel.carrier ≃* K.carrier)) → Absent G K)

def SpectralHistories (B : Embedded Σ₀ S₄) (V : Type) [Group V] : Prop :=
    ∃ N : ℕ,2*g≤N ∧
      ∀ (k : ℕ→LongArc) (s : ∀i,Cutoff (k i)) (T : ∀i,FramedTube (s i)),
        ∃(q : surface g)(A : Fin N→Site Σ₀)(norm : B.NormalizedAt q),
          (∀ i,(A i).knot=k i ∧ HEq (A i).cutoff (s i) ∧ HEq (A i).framed (KnotAbelianization.preferred (T i))) ∧
          TerminalTests B q A norm V

theorem spectral_histories {V : Type} [Group V] (B : Embedded Σ₀ S₄) (u : surface g) (b : Band g)
    (p : Path u (b.core 1)) (ready : MarkedParitySeed.Prepared pos B u b p)
    (excluded : ∀ K : MarkedGroup.{0},(∃x y : commutator K.carrier,¬Commute x y) →
      (¬∃ f : V→*K.carrier,Injective f) → DiskUnmarkedAbsence.All (Exterior B u) K)
    (trans : PositiveTransitive ori) (smooth : SmoothRepresentatives ori)
    (tw : TwistAction Σ₀) (connected : DualGraphConnected Σ₀) (G : List (NonsepVertex Σ₀))
    (gen : tw.Generates G) (centerless : Subgroup.center (MappingClass Σ₀)=⊥)
    (classify : CompactArcClassification Σ₀) (simple : SimpleIsotopy Σ₀) :
    SpectralHistories hg B V := by
  obtain ⟨F,t,_,_,_,_,make⟩:=position_history hg B u b p ready trans smooth tw connected G gen centerless classify
  let D:=List.ofFn F.band++t
  have len : 2*g≤D.length := by simp [D]
  refine ⟨D.length,len,?_⟩
  intro k s T
  obtain ⟨q,A,cuts,n,marks,links,stages,finish⟩:=make k s T
  let d:=MarkedParitySeed.based ori b p
  letI:=ChartedSpace.locallyPathConnectedSpace (Euclid 2) Σ₀.carrier
  letI : PathConnectedSpace Σ₀.carrier:=PathConnectedSpace.of_locallyPathConnectedSpace
  let move : Path q u:=PathConnectedSpace.somePath q u
  obtain ⟨_,_,n₀,faith,tf,clean,ref⟩:=ready
  obtain ⟨_,faith',tf',clean',ref'⟩:=B.move_first move d n₀ faith tf clean ref
  have same:=site_labels ori D A (fun i=>(marks i).2.2.2.1)
  have first : ∀i∈(List.finRange D.length).head?,(atStart move d).cls=(A i).coreCurve.cls := by
    intro i hi
    have v:=congrArg List.head? same
    rw [List.head?_map,show (List.finRange D.length).head?=some i from hi] at v
    exact (Option.some.inj (v.trans (first_label ori F t))).symm
  have old (K : MarkedGroup.{0}) (nm : ∃ x y : commutator K.carrier, ¬Commute x y)
      (h : ¬∃ f : V→*K.carrier,Injective f) : Absent (B.state q n).toMarkedGroup K :=
    DiskUnmarkedAbsence.pull (rebase (move.symm.map B.section.continuous)) (excluded K nm h) _
  refine ⟨q,A,n,fun i=>⟨(marks i).1,(marks i).2.1,(marks i).2.2.1⟩,?_,?_⟩
  · have h := (stages (List.ofFn A).length).1
    change Injective ((B.perform ((List.ofFn A).take (List.ofFn A).length)).push q) at h
    rwa [List.take_length] at h
  · intro facts sep foreign
    have oldAt (i) := old (A i).groupLabel (ProductRecognition.nonmetabelian_of_not_solvable (facts i).nonsolvable) (foreign i)
    obtain ⟨top,smooth⟩:=finish facts sep oldAt simple
    refine ⟨top,smooth,?_,?_⟩
    · have present := (B.polygon_history A facts q (fun i=>(marks i).2.2.2.2.1) cuts n faith' tf'
        (List.finRange D.length) (atStart move d) clean' ref' first links (List.nodup_finRange _) sep).1
      have hn : List.finRange D.length ≠ [] := by
        intro h
        have z:=congrArg List.length h
        simp only [List.length_finRange,List.length_nil] at z
        omega
      refine ⟨(List.finRange D.length).getLast hn,?_⟩
      let judge (L : List (Site Σ₀)) := ¬Absent ((B.perform L).state q (B.normalized_history q L n)).toMarkedGroup
        (A ((List.finRange D.length).getLast hn)).groupLabel
      change judge (List.ofFn A)
      rw [List.ofFn_eq_map]
      exact present _ (by simp [List.getLast?_eq_getLast_of_ne_nil hn])
    · intro K nm absentK diff
      let judge (L : List (Site Σ₀)) := Absent ((B.perform L).state q (B.normalized_history q L n)).toMarkedGroup K
      change judge (List.ofFn A)
      rw [List.ofFn_eq_map]
      exact B.polygon_excludes n faith' tf' (atStart move d) clean' ref' A facts (fun i=>(marks i).2.2.2.2.1)
        cuts (List.finRange D.length) first links (List.nodup_finRange _) K nm (old K nm absentK) (fun i _=>diff i)


theorem positioned_spectrum {J : ClassicalKnot} (P : FramedPresentation J) (inc : OrientedCap.IncompressiblePeriphery J)
    (localFacts : EvenReflectKnot.LocalFacts P.cutoff)
    (trans : PositiveTransitive ori) (smooth : SmoothRepresentatives ori)
    (tw : TwistAction Σ₀) (connected : DualGraphConnected Σ₀) (G : List (NonsepVertex Σ₀))
    (gen : tw.Generates G) (centerless : Subgroup.center (MappingClass Σ₀)=⊥)
    (classify : CompactArcClassification Σ₀) (simple : SimpleIsotopy Σ₀) :
    ∃(B : Embedded Σ₀ S₄)(N : ℕ),2*g≤N ∧
      ∀ (k : ℕ→LongArc) (s : ∀i,Cutoff (k i)) (T : ∀i,FramedTube (s i)),
        ∃(q : surface g)(A : Fin N→Site Σ₀)(norm : B.NormalizedAt q),
          (∀ i,(A i).knot=k i ∧ HEq (A i).cutoff (s i) ∧ HEq (A i).framed (KnotAbelianization.preferred (T i))) ∧
          TerminalTests B q A norm (EvenReflectKnot.localGroup P.cutoff) := by
  obtain ⟨B,u,b,p,ready,excluded⟩:=ForeignParitySeed.all_genera P.arc P.cutoff P.tube
    (P.infinite inc (KnotAbelianization.preferred P.tube)) localFacts g hg
  exact ⟨B,spectral_histories hg B u b p ready excluded trans smooth tw connected G gen centerless classify simple⟩

end EmbeddedSurfaces.Geometry.Seed.FillTransport
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.positioned_spectrum
