import MarkedSphereChronology
import OrderedPolygonCuts
import ArcMarkedGenus

/-! Finite surgery on a rigid list using ordinary compact surface placement.
The cut genus, corrected letters, consecutive equations, and marked leaf
maps are outputs of the construction. -/
noncomputable section
open Function Set Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold OAI.AlgebraicTopology.VanKampen unitInterval
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
namespace EmbeddedSurfaces.Geometry.Rim.History
open ArcMarked
def CompactArcClassification (S : ClosedOriented 2) : Prop := ∀ A : Site S,
    IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ →
    ∀ a : Path (bank A false) (bank A true), IsEmbedding a →
    (∀ t : I,0<(t:ℝ) → (t:ℝ)<1 → (a t).val∉AnnularCut.removed A.cylinder (A.cutoff.d+1)) →
    ∃ r,Nonempty (CompactPairPlacement A a r)

theorem CompactArcClassification.at_genus {S : ClosedOriented 2} {g : ℕ} (h : CompactArcClassification S)
    (genus : HasGenus S g) : RelativeSurfaceClassification S (g-1) := by
  intro A c a emb proper
  obtain ⟨r,⟨m⟩⟩:=h A c a emb proper
  have rank:=m.comparison.genus_eq genus
  have e : r=g-1:=by omega
  exact e ▸ ⟨m⟩
end EmbeddedSurfaces.Geometry.Rim.History

namespace EmbeddedSurfaces.Geometry.Seed.FillTransport
open Rim Rim.History Labels RimIncidence RecognizedTower
variable {g : ℕ} (hg : 3≤g)
local notation "pos" => (show 0<g by omega)
local notation "ori" => integralOrientation g pos
local notation "Σ₀" => closedSurface g pos
local notation "S₄" => roundSphere 4 (Nat.zero_lt_succ 3) fourSphereOrientation

/-- When classical surface coordinates are available, the entire list
of correctly ranked compact cuts is constructed before checking any
terminal knot-group condition. -/
def PositionedHistories (B : Embedded Σ₀ S₄) (head : Band g) : Prop :=
  ∃ (F : Family pos head) (tail : List (Band g)),
    let D:=List.ofFn F.band++tail
    let classes:=D.map (Band.label ori)
    classes.Nodup ∧ classes.IsChain (MeetOnce Σ₀) ∧ (∀ c∈classes,Nonseparating Σ₀ c) ∧ stabilizer Σ₀ classes=⊥ ∧
    ∀ (k : ℕ→LongArc) (s : ∀ i,Cutoff (k i)) (T : ∀ i,FramedTube (s i)),
      ∃ (q : surface g) (A : Fin D.length→Site Σ₀) (cuts : ∀ i,CompactPage (A i)) (norm : B.NormalizedAt q),
        (∀ i,(A i).knot=k i ∧ HEq (A i).cutoff (s i) ∧ HEq (A i).framed (KnotAbelianization.preferred (T i)) ∧
          AnnularCut.core (A i).cylinder=(D.get i).core ∧ q∉AnnularCut.removed (A i).cylinder (A i).cutoff.d ∧ (cuts i).genus=g-1) ∧
        (List.finRange D.length).IsChain (fun i j=>(cuts i).successor (A j)) ∧
        (∀ j : ℕ,let Y:=B.perform ((List.ofFn A).take j)
          Injective (Y.push q) ∧ Y.NormalizedAt q ∧ (integralHomology 1).map (TopCat.ofHom Y.section)=0) ∧
        ((∀ i,(A i).KnotFacts) → DistinctLabels (fun i=>(A i).groupLabel) →
          (∀ i,Absent (B.state q norm).toMarkedGroup (A i).groupLabel) → SimpleIsotopy Σ₀ →
          let Y:=B.perform (List.ofFn A)
          topExtendable Y.surfaceIn=⊥ ∧ smoothExtendable Y.surfaceIn=⊥)

theorem position_history (B : Embedded Σ₀ S₄) (u : surface g) (b : Band g) (p : Path u (b.core 1))
    (ready : MarkedParitySeed.Prepared pos B u b p)
    (trans : PositiveTransitive ori) (smooth : SmoothRepresentatives ori)
    (tw : TwistAction Σ₀) (connected : DualGraphConnected Σ₀) (G : List (NonsepVertex Σ₀))
    (gen : tw.Generates G) (centerless : Subgroup.center (MappingClass Σ₀)=⊥)
    (classify : CompactArcClassification Σ₀) :
    PositionedHistories hg B b := by
  obtain ⟨_,con,n,inj,tf,clean,reflect⟩:=ready
  obtain ⟨F,tail,nd,ch,ns,rig⟩:=anchored ori (by omega) b con trans smooth tw connected G gen centerless
  refine ⟨F,tail,nd,ch,ns,rig,?_⟩
  intro k s T
  let D:=List.ofFn F.band++tail
  have len : 2≤D.length:=by simp [D]; omega
  obtain ⟨q,A,marks⟩:=band_sites ori D k s T
  have same:=site_labels ori D A (fun i=>(marks i).2.2.2.1)
  have classes : List.ofFn (fun i=>(A i).coreCurve.cls)=D.map (Band.label ori) := by rw [List.ofFn_eq_map]; exact same
  have allns (i) : Nonseparating Σ₀ (A i).coreCurve.cls := ns _ (classes ▸ List.mem_ofFn.mpr ⟨i,rfl⟩)
  obtain ⟨w,hw,C,out,links⟩:=prepare_in_order len A q (fun i=>(marks i).2.2.2.2) allns
    (classes.symm ▸ ch) (g-1) (by omega) (classify.at_genus (closedSurface_hasGenus g pos))
  let L (i) := (A i).scale (w i) (hw i)
  let d:=MarkedParitySeed.based ori b p
  letI:=ChartedSpace.locallyPathConnectedSpace (Euclid 2) Σ₀.carrier
  letI : PathConnectedSpace Σ₀.carrier:=PathConnectedSpace.of_locallyPathConnectedSpace
  let move : Path q u:=PathConnectedSpace.somePath q u
  obtain ⟨norm,faith,tors,clean',ref'⟩:=B.move_first move d n inj tf clean reflect
  have core (i) : AnnularCut.core (L i).cylinder=(D.get i).core :=
    ((A i).scale_core _ _).trans (marks i).2.2.2.1
  refine ⟨q,L,C,norm,fun i=>⟨(marks i).1,(marks i).2.1,(marks i).2.2.1,core i,(out i).1,(out i).2⟩,links,?_,?_⟩
  · intro j Y
    let xs:=(List.ofFn L).take j
    have norm':=B.normalized_history q xs norm
    exact ⟨B.faithful_history q xs faith,norm',section_first_homology_zero Y.surfaceIn Y.tube q norm'.choose_spec.2⟩
  · intro facts sep old simple Y
    have same':=site_labels ori D L core
    have f : ∀ i∈(List.finRange D.length).head?,(atStart move d).cls=(L i).coreCurve.cls := by
      intro i hi
      have v:=congrArg List.head? same'
      rw [List.head?_map,show (List.finRange D.length).head?=some i from hi] at v
      exact (Option.some.inj (v.trans (first_label ori F tail))).symm
    have bound:=B.sphere_polygon_bound norm faith tors (atStart move d) clean' ref' L facts (fun i=>(out i).1)
      C (List.finRange D.length) f links (List.nodup_finRange _) sep old simple
    dsimp only at bound
    change topExtendable (B.perform (List.ofFn L)).surfaceIn=⊥ ∧ smoothExtendable (B.perform (List.ofFn L)).surfaceIn=⊥
    rw [List.ofFn_eq_map]
    exact bound.2.2 (same'.symm ▸ rig)

theorem positioned_sphere {J : ClassicalKnot} (P : FramedPresentation J) (inc : OrientedCap.IncompressiblePeriphery J)
    (facts : EvenReflectKnot.LocalFacts P.cutoff)
    (trans : PositiveTransitive ori) (smooth : SmoothRepresentatives ori)
    (tw : TwistAction Σ₀) (connected : DualGraphConnected Σ₀) (G : List (NonsepVertex Σ₀))
    (gen : tw.Generates G) (centerless : Subgroup.center (MappingClass Σ₀)=⊥)
    (classify : CompactArcClassification Σ₀) :
    ∃ (B : Embedded Σ₀ S₄) (u : surface g) (b : Band g) (p : Path u (b.core 1)),
      MarkedParitySeed.Prepared pos B u b p ∧ PositionedHistories hg B b := by
  obtain ⟨B,u,b,p,R⟩:=MarkedParitySeed.all_genera P.arc P.cutoff P.tube
    (P.infinite inc (KnotAbelianization.preferred P.tube)) facts g hg
  exact ⟨B,u,b,p,R,position_history hg B u b p R trans smooth tw connected G gen centerless classify⟩

end EmbeddedSurfaces.Geometry.Seed.FillTransport
#print axioms EmbeddedSurfaces.Geometry.Rim.History.CompactArcClassification.at_genus
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.positioned_sphere
