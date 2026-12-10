import PhysicalReverseInduction
import EmbeddedSurfaces.Surface.LabelRecovery

/-! Transfer signed recovery at the marked terminal exterior to an actual
pointwise stabilizer of unoriented curve classes and hence to both
extendable mapping-class subgroups. -/
noncomputable section
open Function Set OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Rim.History
open RimIncidence RecognizedTower SurgerySpan Labels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

private def sameClass {G : Type*} [Group G] (x y : G) : Prop := IsConj x y ∨ IsConj x⁻¹ y

private theorem inv_conj {G : Type*} [Group G] {x y : G} (h : IsConj x y) : IsConj x⁻¹ y⁻¹ := by
  obtain ⟨u,e⟩:=isConj_iff.mp h
  exact isConj_iff.mpr ⟨u,by rw [←e]; simp [mul_assoc]⟩

private theorem flip {G : Type*} [Group G] {x y : G} : sameClass x y → sameClass y x := by
  rintro (h|h)
  · exact Or.inl h.symm
  · exact Or.inr (by simpa using (inv_conj h).symm)

private theorem combine {G : Type*} [Group G] {x y z : G} (f : sameClass x y) (g : sameClass y z) : sameClass x z := by
  rcases f with u|u <;> rcases g with v|v
  · exact Or.inl (u.trans v)
  · exact Or.inr ((inv_conj u).trans v)
  · exact Or.inr (u.trans v)
  · exact Or.inl (by simpa using (inv_conj u).trans v)

private theorem mapClass {G H : Type*} [Group G] [Group H] (f : G ≃* H) {x y : G}
    (h : sameClass x y) : sameClass (f x) (f y) := by
  rcases h with v|v
  · exact Or.inl (f.toMonoidHom.map_isConj v)
  · exact Or.inr (by simpa using f.toMonoidHom.map_isConj v)

private theorem signed_iff {G : Type*} [Group G] (x y : G) :
    sameClass x y ↔ ∃ u, y=MulAut.conj u x ∨ y=MulAut.conj u x⁻¹ := by
  constructor
  · rintro (c|c)
    · obtain ⟨g,e⟩:=isConj_iff.mp c; exact ⟨g,Or.inl e.symm⟩
    · obtain ⟨g,e⟩:=isConj_iff.mp c; exact ⟨g,Or.inr e.symm⟩
  · rintro ⟨g,h|h⟩
    · exact Or.inl (isConj_iff.mpr ⟨g,h.symm⟩)
    · exact Or.inr (isConj_iff.mpr ⟨g,h.symm⟩)

/-- A recovered cyclic generator also fixes the signed conjugacy class of
every based representative of that unoriented curve. -/
theorem signed_recovery_of_match {G : Type*} [Group G] (Φ : G ≃* G) {d e : G}
    (matchCurve : IsConj d e ∨ IsConj d⁻¹ e)
    (hit : ∃ u, Φ e=MulAut.conj u e ∨ Φ e=MulAut.conj u e⁻¹) :
    ∃ u, Φ d=MulAut.conj u d ∨ Φ d=MulAut.conj u d⁻¹ :=
  (signed_iff ..).mp (combine (combine matchCurve ((signed_iff ..).mpr hit)) (flip (mapClass Φ matchCurve)))

variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X) (q : S.carrier)
    (norm : B.NormalizedAt q) {I : Type} (labels : I → MarkedGroup.{0})
    (sites : List (Site S)) (l : List (Entry I (Loops S.carrier q)))

/-- The terminal identification and positive calibration yield subgroup
bounds for every list of actual nonseparating simple curves whose based
turns occur among the cut generators, up to conjugacy and inversion. -/
theorem Embedded.extendable_labels (faith : Injective (B.push q)) (tf : IsMulTorsionFree (Exterior B q))
    (knots : ∀ i, KnotDatum (labels i))
    (first : ∀ e ∈ l.head?, Ready labels (B.state_normalized q norm faith tf) e)
    (chain : l.IsChain (fun e f => Follows e.cut f.cut)) (distinct : (l.map Entry.label).Nodup)
    (separate : DistinctLabels labels) (absent : ∀ i, Absent (B.state q norm).toMarkedGroup (labels i)) :
    ∃ z : State (Loops S.carrier q), Nonempty (RecognizedTower.History (B.state q norm) labels z (l.map Entry.record)) ∧
      let Y := B.perform sites
      ∀ J : Exterior Y q ≃* z.carrier, J (Boundary.meridian Y.tube.boundary q)=z.mark.meridian →
      (∀ u, J (Y.push q u)=z.pushOff u) →
      (∃ k ≠ 1, PositiveMeridianClasses.classes Y.surfaceIn (Y.section q)={k}) →
      ∀ D : List (BasedCurve S q), SimpleIsotopy S → (∀ d∈D, Nonseparating S d.cls) →
      (∀ d∈D, ∃ e∈l, IsConj d.element e.cut.curve ∨ IsConj d.element⁻¹ e.cut.curve) →
      let H:=stabilizer S (D.map fun d => d.cls)
      topExtendable Y.surfaceIn≤H ∧ smoothExtendable Y.surfaceIn≤H ∧
      (H=⊥ → topExtendable Y.surfaceIn=⊥ ∧ smoothExtendable Y.surfaceIn=⊥) := by
  obtain ⟨z,hist,rec⟩:=B.recover_extendable q norm labels sites l faith tf knots first chain distinct separate absent
  refine ⟨z,hist,?_⟩
  intro Y J mer push cal D simple nonsep identified H
  have top : topExtendable Y.surfaceIn≤H := by
    intro m hm a ha
    obtain ⟨d,hd,rfl⟩:=List.mem_map.mp ha
    obtain ⟨f,eqn,all⟩:=rec J mer push cal m hm
    obtain ⟨e,he,w⟩:=identified d hd
    letI := ChartedSpace.locallyPathConnectedSpace (Euclid 2) S.carrier
    letI : PathConnectedSpace S.carrier:=PathConnectedSpace.of_locallyPathConnectedSpace
    let δ : Arrow q (f.val q):=.mk (PathConnectedSpace.somePath q (f.val q))
    let Φ:=Based.equivalence f.val δ
    rw [←eqn]
    exact fixed_of_recovered simple d (nonsep d hd) f δ (signed_recovery_of_match Φ w (all δ e he))
  refine ⟨top,(smoothExtendable_le_topExtendable _).trans top,fun trivial => ?_⟩
  have htop : topExtendable Y.surfaceIn=⊥:=le_bot_iff.mp (trivial ▸ top)
  exact ⟨htop,smoothExtendable_eq_bot _ htop⟩

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.extendable_labels
