import PhysicalChronology
import PhysicalExtendableLabels

/-! Mapping classes of the final embedded surface in a finite geometric surgery history. -/
noncomputable section
open Set Function OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Rim.History
open RimIncidence RecognizedTower SurgerySpan Labels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {S : ClosedOriented 2} {X : ClosedOriented 4} {I : Type}

/-- Every extending surface class fixes every matched curve of the labelled
system. When its pointwise stabilizer is trivial, both extendable subgroups
of this same actual terminal embedding are trivial. -/
theorem Embedded.extendable_of_local_cuts (B : Embedded S X)
    (labels : I → MarkedGroup.{0}) (knots : ∀ i,KnotDatum (labels i)) (q : S.carrier)
    (n : B.NormalizedAt q) (faith : Injective (B.push q)) (tf : IsMulTorsionFree (Exterior B q))
    (sites : List (Site S)) (entries : List (Entry I (Loops S.carrier q)))
    (localCuts : CutsAlong labels knots q B sites entries)
    (ready : ∀ e∈entries.head?, Ready labels (B.state_normalized q n faith tf) e)
    (chain : entries.IsChain (fun e f => Follows e.cut f.cut)) (distinct : (entries.map Entry.label).Nodup)
    (separate : DistinctLabels labels) (absent : ∀ i,Absent (B.state q n).toMarkedGroup (labels i))
    (D : List (BasedCurve S q)) (simple : SimpleIsotopy S) (nonsep : ∀ d∈D,Nonseparating S d.cls)
    (identified : ∀ d∈D,∃ e∈entries, IsConj d.element e.cut.curve ∨ IsConj d.element⁻¹ e.cut.curve) :
    let Y:=B.perform sites
    (∃ k≠1, PositiveMeridianClasses.classes Y.surfaceIn (Y.section q)={k}) →
    let H:=stabilizer S (D.map fun d=>d.cls)
    topExtendable Y.surfaceIn≤H ∧ smoothExtendable Y.surfaceIn≤H ∧
      (H=⊥ → topExtendable Y.surfaceIn=⊥ ∧ smoothExtendable Y.surfaceIn=⊥) := by
  intro Y singleton H
  obtain ⟨χ,sign,null⟩:=B.normalized_history q sites n
  have derived : (Boundary.sectionHom Y.tube.boundary q).range ≤ commutator _ := by
    rintro _ ⟨x,rfl⟩
    rw [←Group.Abelianization.ker_of]
    exact null x
  have recov:=B.physical_recovery labels knots q n faith tf sites entries localCuts ready chain distinct separate absent
  have top : topExtendable Y.surfaceIn≤H := by
    rintro m ⟨h,hc,rfl⟩ c hmem
    obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hmem
    obtain ⟨e,he,matchCurve⟩:=identified d hd
    letI := ChartedSpace.locallyPathConnectedSpace (Euclid 2) S.carrier
    letI : PathConnectedSpace S.carrier:=PathConnectedSpace.of_locallyPathConnectedSpace
    let δ : Arrow q (h.2.val q):=.mk (PathConnectedSpace.somePath q (h.2.val q))
    obtain ⟨a,meridian,push⟩:=PositiveMeridianClasses.normalized (F:=Y.surfaceIn) Y.tube q χ sign derived singleton h hc δ
    let Φ:=Based.equivalence h.2.val δ
    have hit:=recov Φ (Based.equivalence (ProductTube.exteriorAction (F:=Y.surfaceIn) h hc) a)
      meridian (fun x=>DFunLike.congr_fun push x) e he
    exact fixed_of_recovered simple d (nonsep d hd) h.2 δ (signed_recovery_of_match Φ matchCurve hit)
  refine ⟨top,(smoothExtendable_le_topExtendable _).trans top,fun trivial=>?_⟩
  have all : topExtendable Y.surfaceIn=⊥:=le_bot_iff.mp (trivial ▸ top)
  exact ⟨all,smoothExtendable_eq_bot _ all⟩
end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.extendable_of_local_cuts
