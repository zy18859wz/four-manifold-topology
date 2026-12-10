import OrdinarySphereHistory
import ForeignParitySeed

/-! Rule out all selected labels in the same physical seed using a
condition on the individual knot groups, independent of surface exteriors. -/
noncomputable section
open Function Set Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
namespace EmbeddedSurfaces.Geometry.Seed.FillTransport
open Rim Rim.History RimIncidence Labels RecognizedTower RoofStep
variable {g : ℕ} (hg : 3≤g)
local notation "pos" => (show 0<g by omega)
local notation "ori" => integralOrientation g pos
local notation "Σ₀" => closedSurface g pos
local notation "S₄" => roundSphere 4 (Nat.zero_lt_succ 3) fourSphereOrientation

/-- If every later local knot group excludes an injected copy of the
fixed vertical knot group, reverse induction yields triviality of both
actual extendable subgroups. The classifying data are on compact surfaces
with a proper arc. They do not specify bases, relators or exteriors. -/
theorem foreign_sphere {J : ClassicalKnot} (P : FramedPresentation J) (inc : OrientedCap.IncompressiblePeriphery J)
    (localFacts : EvenReflectKnot.LocalFacts P.cutoff)
    (trans : PositiveTransitive ori) (smooth : SmoothRepresentatives ori)
    (tw : TwistAction Σ₀) (connected : DualGraphConnected Σ₀) (G : List (NonsepVertex Σ₀))
    (gen : tw.Generates G) (centerless : Subgroup.center (MappingClass Σ₀)=⊥)
    (classify : CompactArcClassification Σ₀) (simple : SimpleIsotopy Σ₀) :
    ∃ (B : Embedded Σ₀ S₄) (u : surface g) (b : Band g) (p : Path u (b.core 1)),
      MarkedParitySeed.Prepared pos B u b p ∧
      ∃ (F : Family pos b) (tail : List (Band g)),let D:=List.ofFn F.band++tail
        let cls:=D.map (Band.label ori)
        cls.Nodup ∧ cls.IsChain (MeetOnce Σ₀) ∧ stabilizer Σ₀ cls=⊥ ∧
        ∀ (k : ℕ→LongArc) (s : ∀ i,Cutoff (k i)) (T : ∀ i,FramedTube (s i)),
          ∃ (q : surface g) (A : Fin D.length→Site Σ₀),
            (∀ i,(A i).knot=k i ∧ HEq (A i).cutoff (s i) ∧ HEq (A i).framed (KnotAbelianization.preferred (T i)) ∧
              AnnularCut.core (A i).cylinder=(D.get i).core) ∧
            (∀ n : ℕ,let Y:=B.perform ((List.ofFn A).take n)
              Injective (Y.push q) ∧ Y.NormalizedAt q ∧ (integralHomology 1).map (TopCat.ofHom Y.section)=0) ∧
            ((∀ i,(A i).KnotFacts) → DistinctLabels (fun i=>(A i).groupLabel) →
              (∀ i,¬∃ f : EvenReflectKnot.localGroup P.cutoff →* (A i).groupLabel.carrier,Injective f) →
              let Y:=B.perform (List.ofFn A)
              topExtendable Y.surfaceIn=⊥ ∧ smoothExtendable Y.surfaceIn=⊥) := by
  obtain ⟨B,u,b,p,R,excluded⟩:=ForeignParitySeed.all_genera P.arc P.cutoff P.tube
    (P.infinite inc (KnotAbelianization.preferred P.tube)) localFacts g hg
  obtain ⟨F,t,nd,ch,_,stab,construct⟩:=position_history hg B u b p R trans smooth tw connected G gen centerless classify
  refine ⟨B,u,b,p,R,F,t,nd,ch,stab,?_⟩
  intro k s T
  obtain ⟨q,A,_,n,marks,_,stages,close⟩:=construct k s T
  refine ⟨q,A,fun i=>⟨(marks i).1,(marks i).2.1,(marks i).2.2.1,(marks i).2.2.2.1⟩,stages,?_⟩
  intro facts separate foreign
  apply close facts separate _ simple
  intro i
  letI:=ChartedSpace.locallyPathConnectedSpace (Euclid 2) Σ₀.carrier
  letI : PathConnectedSpace Σ₀.carrier:=PathConnectedSpace.of_locallyPathConnectedSpace
  let move : Path u q:=PathConnectedSpace.somePath u q
  have eff:=excluded (A i).groupLabel (ProductRecognition.nonmetabelian_of_not_solvable (facts i).nonsolvable) (foreign i)
  exact DiskUnmarkedAbsence.pull (rebase (move.map B.section.continuous)) eff _
end EmbeddedSurfaces.Geometry.Seed.FillTransport
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.foreign_sphere
