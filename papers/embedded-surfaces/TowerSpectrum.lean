import OldCentralizers

/-! The simultaneous marked spectrum at every level of an actual surgery
tower. Earlier blocks keep their original inclusions and centralizers. -/
namespace EmbeddedSurfaces.TowerSpectrum
open Alexander Amalgam ProductRecognition RecognizedTower MarkedRecognition
universe u v w

variable {A K L : MarkedGroup.{u}}

/-- The actual embedded copy of a knot product, with its circle and
positive meridian and the intrinsic characterization at this stage. -/
structure Block (A K : MarkedGroup.{u}) where
  embedding : K.carrier × RimSurgery.Cyclic →* A.carrier
  injective : Function.Injective embedding
  marked : embedding (K.mark.meridian,1) = A.mark.meridian
  centerless : Subgroup.center K.carrier = ⊥
  nonmeta : ∃ s t : commutator K.carrier, ¬Commute s t
  derived : embedding (1,Multiplicative.ofAdd 1) ∈ commutator A.carrier
  powers : ∀ n : ℤ, n ≠ 0 → Subgroup.centralizer {embedding (1,Multiplicative.ofAdd n)} = embedding.range
  uniqueClass : ∀ (C : Subgroup A.carrier) (u : C), Realizes A.mark.meridian K.mark.meridian C u →
    ∃ q, C = embedding.range.map (MulAut.conj q).toMonoidHom ∧ (u : A.carrier) = MulAut.conj q A.mark.meridian

private theorem nonab_of_nonmeta {G : Type*} [Group G] (hn : ∃ s t : commutator G, ¬Commute s t) :
    ∃ x y : G, ¬Commute x y := by
  obtain ⟨s,t,hs⟩ := hn
  exact ⟨s,t,fun h => hs ((commute_map_iff (commutator G).subtype_injective).mp h)⟩

theorem Block.realizes (B : Block A K) :
    Realizes A.mark.meridian K.mark.meridian B.embedding.range
      ⟨B.embedding (K.mark.meridian,1),⟨_,rfl⟩⟩ := by
  rw [← B.marked]
  exact product_realizes _ B.injective B.centerless (nonab_of_nonmeta B.nonmeta) _
    (B.powers 1 one_ne_zero).symm B.derived

/-- Part (iii): the conjugating element can be taken in the meridian
centralizer, because the very same conjugation identifies both marks. -/
theorem Block.recognizes_in_meridian_centralizer (B : Block A K)
    (f : A.carrier ≃* A.carrier) (hm : f A.mark.meridian = A.mark.meridian) :
    ∃ q ∈ Subgroup.centralizer {A.mark.meridian},
      B.embedding.range.map f.toMonoidHom = B.embedding.range.map (MulAut.conj q).toMonoidHom := by
  obtain ⟨q,hc,hq⟩ := B.uniqueClass _ _ (hm ▸ B.realizes.map f)
  change f (B.embedding (K.mark.meridian,1)) = q * A.mark.meridian * q⁻¹ at hq
  rw [B.marked,hm] at hq
  exact ⟨q,Subgroup.mem_centralizer_singleton_iff.mpr
    (by change q * A.mark.meridian = A.mark.meridian * q; simpa [mul_assoc] using congrArg (· * q) hq.symm),hc⟩

private theorem circle_power {K H : Type*} [Group K] [Group H] (j : K × RimSurgery.Cyclic →* H) (n : ℤ) :
    j (1,Multiplicative.ofAdd 1) ^ n = j (1,Multiplicative.ofAdd n) := by
  rw [← map_zpow]
  congr 1
  exact Prod.ext (one_zpow _) (Multiplicative.toAdd.injective (by simp))

/-- Every nonidentity element of the actual vertex center is derived
and has ambient centralizer the whole original product vertex. -/
theorem Block.centralizer_of_central (B : Block A K) {x : A.carrier}
    (hx : x ∈ CurveRecovery.vertexCenter B.embedding.range) (hne : x ≠ 1) :
    x ∈ commutator A.carrier ∧ Subgroup.centralizer {x} = B.embedding.range := by
  rw [vertex_center _ B.injective B.centerless] at hx
  obtain ⟨n,rfl⟩ := hx
  have hn : n ≠ 0 := fun h => hne (by simp [h])
  exact ⟨(commutator _).zpow_mem B.derived n,by
    change Subgroup.centralizer {B.embedding (1,Multiplicative.ofAdd 1) ^ n} = _
    rw [circle_power,B.powers n hn]⟩

private theorem circle_order {K H : Type*} [Group K] [Group H] (j : K × RimSurgery.Cyclic →* H)
    (hj : Function.Injective j) {n : ℤ} (hn : n ≠ 0) : j (1,Multiplicative.ofAdd n) ≠ 1 :=
  fun he => hn (congrArg (fun z : K × RimSurgery.Cyclic => z.2.toAdd) (hj (he.trans j.map_one.symm)))

variable {P : Type v} [Group P] {s : State.{u} P} {d : P}

/-- The actual new block at any group-only rim attachment. -/
def bornAt (h : A.carrier) (hc : Commute A.mark.meridian h)
    (hyp : Conditions (K := K.carrier) A.mark h hc) (ha : Absent A K) :
    Block (PreliminarySpectrum.rim A K h hc) K where
  embedding := productVertex A.mark K.mark (h) hc
  injective := by
    apply Monoid.PushoutI.of_injective (i := true)
    intro i
    cases i
    · exact hyp.edgeInjective
    · exact (Rim.proj_split K.mark).injective
  marked := rfl
  centerless := hyp.centerless
  nonmeta := hyp.nonmetabelian
  derived := by
    change productVertex A.mark K.mark (h) hc _ ∈ commutator (Rim.Pushout A.mark K.mark (h) hc)
    rw [show productVertex A.mark K.mark (h) hc (1,Multiplicative.ofAdd 1) =
      oldVertex A.mark K.mark (h) hc (h) from
      ConcreteRimStep.slope_identification A.mark K.mark (MonoidHom.id A.carrier) h hc]
    have hh := Subgroup.mem_map_of_mem (oldVertex A.mark K.mark (h) hc) hyp.nullHomology
    rw [map_commutator_eq] at hh
    exact Subgroup.commutator_mono le_top le_top hh
  powers := by
    intro n hn
    apply AmalgamCentralizer.rim_circle_centralizer _ _ hyp.edgeInjective (Rim.proj_split K.mark).injective n
    exact hyp.transporter 0 n hn
  uniqueClass := fun _ _ hr => unique_class hyp ha hr

def born (t : Surgery s K d) (ha : Absent s.toMarkedGroup K) : Block t.result.toMarkedGroup K :=
  bornAt (s.pushOff d) t.commute t.conditions ha

private theorem lift_pair {A H : Type*} [Group A] [Group H] (i : A →* H) (r : H →* A)
    (hri : Function.LeftInverse r i) (B : Subgroup A) (v : A)
    (C : Subgroup H) (u : C) (p : H)
    (hsmall : C.map (MulAut.conj p).toMonoidHom ≤ i.range) (q : A)
    (hsub : (C.map (MulAut.conj p).toMonoidHom).map r = B.map (MulAut.conj q).toMonoidHom)
    (hmark : r (MulAut.conj p (u : H)) = MulAut.conj q v) :
    ∃ g : H, C = (B.map i).map (MulAut.conj g).toMonoidHom ∧ (u : H) = MulAut.conj g (i v) := by
  let D := C.map (MulAut.conj p).toMonoidHom
  have hir {x : H} (hx : x ∈ D) : i (r x) = x := by
    obtain ⟨w,rfl⟩ := hsmall hx
    rw [hri]
  have hs : (D.map r).map i = D := by
    ext x
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact (hir hw).symm ▸ hw
    · intro hx
      exact ⟨r x,⟨_,hx,rfl⟩,hir hx⟩
  have hs' : D = (B.map i).map (MulAut.conj (i q)).toMonoidHom := by
    rw [← hs,show D.map r = _ from hsub,Subgroup.map_map,Subgroup.map_map]
    congr 1
    ext x
    simp [MulAut.conj_apply]
  have hi := congrArg (Subgroup.map (MulAut.conj p⁻¹).toMonoidHom) hs'
  have hu := hir (show MulAut.conj p (u : H) ∈ D from ⟨u,u.property,rfl⟩)
  rw [hmark] at hu
  refine ⟨p⁻¹ * i q,?_,?_⟩
  · have hid : ((1 : H ≃* H) : H →* H) = MonoidHom.id H := rfl
    have hpq : ((B.map i).map (MulAut.conj (i q)).toMonoidHom).map (MulAut.conj p⁻¹).toMonoidHom =
        (B.map i).map (MulAut.conj (p⁻¹ * i q)).toMonoidHom := by
      rw [Subgroup.map_map]
      congr 1
      ext x
      simp [MulAut.conj_apply,mul_assoc]
    rw [hpq] at hi
    convert hi using 1
    simp [D,Subgroup.map_map,← MulEquiv.toMonoidHom_trans,← MulAut.mul_def,hid]
  · have eqn := congrArg (MulAut.conj p⁻¹) hu.symm
    simpa [MulAut.conj_apply,mul_assoc] using eqn

/-- An existing product block after a surgery with a distinct marked knot.
The embedding is literally the old embedding followed by the old vertex
inclusion. -/
def extendAt (B : Block A L) (h : A.carrier) (hc : Commute A.mark.meridian h)
    (hyp : Conditions (K := K.carrier) A.mark h hc) (distinct : PreliminarySpectrum.Different K L) :
    Block (PreliminarySpectrum.rim A K h hc) L := by
  let i := oldVertex A.mark K.mark (h) hc
  let r := Rim.toOld A.mark K.mark (h) hc
  have hri : Function.LeftInverse r i := retract_left _ _ _ _
  have hm : (PreliminarySpectrum.rim A K h hc).mark.meridian = i A.mark.meridian :=
    ConcreteRimStep.meridian_identification A.mark K.mark (MonoidHom.id A.carrier) h hc
  refine ⟨i.comp B.embedding,hri.injective.comp B.injective,?_,B.centerless,B.nonmeta,?_,?_,?_⟩
  · change i (B.embedding _) = _
    rw [B.marked,hm]
  · have hh := Subgroup.mem_map_of_mem i B.derived
    rw [map_commutator_eq] at hh
    exact Subgroup.commutator_mono le_top le_top hh
  · intro n hn
    let z := B.embedding (1,Multiplicative.ofAdd n)
    have hder : z ∈ commutator A.carrier := by
      change B.embedding (1,Multiplicative.ofAdd n) ∈ _
      rw [← circle_power]
      exact (commutator _).zpow_mem B.derived n
    have hnon : ∃ x y : Subgroup.centralizer {z}, ¬Commute x y := by
      rw [show Subgroup.centralizer {z} = _ from B.powers n hn]
      exact B.realizes.nonabelian
    change Subgroup.centralizer {i z} = (i.comp B.embedding).range
    rw [persistent_centralizer hyp z hder (circle_order _ B.injective hn) hnon,
      show Subgroup.centralizer {z} = _ from B.powers n hn,MonoidHom.range_comp]
  · intro C u hr
    obtain ⟨p,hp,hr'⟩ := inherit_distinct hyp B.nonmeta distinct hr
    obtain ⟨q,hq,hu⟩ := B.uniqueClass _ _ hr'
    change ∃ q : Rim.Pushout A.mark K.mark (h) hc,
      C = (i.comp B.embedding).range.map (MulAut.conj q).toMonoidHom ∧ u.val = MulAut.conj q ((PreliminarySpectrum.rim A K h hc).mark.meridian : Rim.Pushout A.mark K.mark (h) hc)
    rw [MonoidHom.range_comp,hm]
    exact lift_pair i r hri B.embedding.range _ C u p hp q hq hu

def extend (B : Block s.toMarkedGroup L) (t : Surgery s K d)
    (distinct : PreliminarySpectrum.Different K L) : Block t.result.toMarkedGroup L :=
  extendAt B (s.pushOff d) t.commute t.conditions distinct

variable {I : Type w} {seed final : State.{u} P} {labels : I → MarkedGroup.{u}} {records : List (I × P)}


/-- A chronological tower of marked group pushouts; no surface map is
needed to classify its spectrum. This includes vertical surgeries. -/
inductive RimHistory {I : Type w} (seed : MarkedGroup.{u}) (labels : I → MarkedGroup.{u}) :
    MarkedGroup.{u} → List I → Type (max (u+1) w) where
  | start : RimHistory seed labels seed []
  | add {old indices} (history : RimHistory seed labels old indices)
      (i : I) (fresh : i ∉ indices) (h : old.carrier) (hc : Commute old.mark.meridian h)
      (hyp : Conditions (K := (labels i).carrier) old.mark h hc) :
      RimHistory seed labels (PreliminarySpectrum.rim old (labels i) h hc) (indices ++ [i])

variable {S A F : MarkedGroup.{u}} {indices : List I}

theorem RimHistory.absent_external (H : RimHistory S labels A indices)
    (nonmeta : ∃ x y : commutator F.carrier, ¬Commute x y) (initial : Absent S F)
    (different : ∀ i ∈ indices, PreliminarySpectrum.Different (labels i) F) : Absent A F := by
  induction H with
  | start => exact initial
  | add prev i fresh h hc hyp ih =>
    intro C u hr
    obtain ⟨_,_,old⟩ := inherit_distinct hyp nonmeta (different i (by simp)) hr
    exact ih (fun j hj => different j (by simp [hj])) _ _ old

/-- Simultaneous recognition and persistence at every stage of the actual
group-only tower, without any surface-side hypotheses. -/
theorem RimHistory.blocks (H : RimHistory S labels A indices) (pairwise : DistinctLabels labels)
    (initial : ∀ i, Absent S (labels i)) (i : I) (used : i ∈ indices) :
    Nonempty (Block A (labels i)) := by
  induction H with
  | start => simp at used
  | add prev j fresh h hc hyp ih =>
    by_cases he : i = j
    · subst j
      exact ⟨bornAt h hc hyp (prev.absent_external hyp.nonmetabelian (initial i)
        (fun j hj => pairwise j i (fun h => fresh (h ▸ hj))))⟩
    · obtain ⟨B⟩ := ih (by simpa [he] using used)
      exact ⟨extendAt B h hc hyp (pairwise j i (Ne.symm he))⟩

/-- For an arbitrary nonmetabelian label absent initially, realization
is equivalent to marked isomorphism with one of the labels actually
introduced. Uniqueness and meridian-centralizing conjugators are
recorded by the corresponding block. -/
theorem RimHistory.spectrum (H : RimHistory S labels A indices) (pairwise : DistinctLabels labels)
    (initial : ∀ i, Absent S (labels i))
    (nonmeta : ∃ s t : commutator F.carrier, ¬Commute s t) (base : Absent S F) :
    (∃ (C : Subgroup A.carrier) (u : C), Realizes A.mark.meridian F.mark.meridian C u) ↔
      ∃ i ∈ indices, ∃ e : (labels i).carrier ≃* F.carrier, e (labels i).mark.meridian = F.mark.meridian := by
  classical
  constructor
  · rintro ⟨C,u,hr⟩
    by_contra h
    apply H.absent_external nonmeta base (fun i hi he => h ⟨i,hi,he⟩) C u hr
  · rintro ⟨i,hi,e,he⟩
    obtain ⟨B⟩ := H.blocks pairwise initial i hi
    obtain ⟨f,hf⟩ := B.realizes.quotientMark
    refine ⟨_,_,{ B.realizes with quotientMark := ⟨f.trans e,?_⟩ }⟩
    exact (congrArg e hf).trans he

/-- The preliminary disk amalgams need no hypothesis on their marked
spectrum. Relative to an abelian starting group they introduce no
nonmetabelian labels, even if disk knots repeat. -/
theorem spectrum_after_disks {origin : MarkedGroup.{u}}
    (disks : PreliminarySpectrum.Preparation origin S [])
    (abelian : ∀ x y : origin.carrier, Commute x y)
    (H : RimHistory S labels A indices) (pairwise : DistinctLabels labels)
    (knotGroups : ∀ i, ¬Group.IsSolvable (labels i).carrier)
    (target : ¬Group.IsSolvable F.carrier) :
    (∃ (C : Subgroup A.carrier) (u : C), Realizes A.mark.meridian F.mark.meridian C u) ↔
      ∃ i ∈ indices, ∃ e : (labels i).carrier ≃* F.carrier, e (labels i).mark.meridian = F.mark.meridian := by
  refine H.spectrum pairwise ?_ (nonmetabelian_of_not_solvable target) ?_
  · exact fun i => disks.absent (nonmetabelian_of_not_solvable (knotGroups i))
      (PreliminarySpectrum.absent_in_abelian origin _ abelian) (by simp)
  · exact disks.absent (nonmetabelian_of_not_solvable target)
      (PreliminarySpectrum.absent_in_abelian origin _ abelian) (by simp)

/-- The group tower underlying a surgery history retains the original
positive markings and inclusions. -/
noncomputable def underlyingHistory (H : History seed labels final records) :
    RimHistory seed.toMarkedGroup labels final.toMarkedGroup (records.map Prod.fst) := by
  induction H with
  | start => exact .start
  | @add old rec prev i d fresh t ih =>
    have e : PreliminarySpectrum.rim old.toMarkedGroup (labels i) (old.pushOff d) t.commute =
        t.result.toMarkedGroup := rfl
    rw [← e,List.map_append]
    exact RimHistory.add ih i fresh _ t.commute t.conditions

/-- At any later stage, each previously introduced label has its own
embedded product with the complete power-centralizer and simultaneous
uniqueness statements. -/
theorem blocks_at_every_stage (H : History seed labels final records)
    (pairwise : DistinctLabels labels) (initial : ∀ i, Absent seed.toMarkedGroup (labels i))
    (i : I) (occurs : i ∈ records.map Prod.fst) : Nonempty (Block final.toMarkedGroup (labels i)) :=
  (underlyingHistory H).blocks pairwise initial i occurs

end EmbeddedSurfaces.TowerSpectrum

#print axioms EmbeddedSurfaces.TowerSpectrum.Block.realizes
#print axioms EmbeddedSurfaces.TowerSpectrum.Block.recognizes_in_meridian_centralizer
#print axioms EmbeddedSurfaces.TowerSpectrum.Block.centralizer_of_central
#print axioms EmbeddedSurfaces.TowerSpectrum.born
#print axioms EmbeddedSurfaces.TowerSpectrum.extend
#print axioms EmbeddedSurfaces.TowerSpectrum.blocks_at_every_stage

#print axioms EmbeddedSurfaces.TowerSpectrum.bornAt
#print axioms EmbeddedSurfaces.TowerSpectrum.extendAt
#print axioms EmbeddedSurfaces.TowerSpectrum.RimHistory.absent_external
#print axioms EmbeddedSurfaces.TowerSpectrum.RimHistory.blocks
#print axioms EmbeddedSurfaces.TowerSpectrum.RimHistory.spectrum
#print axioms EmbeddedSurfaces.TowerSpectrum.spectrum_after_disks
