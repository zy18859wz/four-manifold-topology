import RecognizedTower

/-! Marked spectra of the preliminary meridian amalgams and the
vertical-boundary surgery stages. No injective surface push-off or
curve recovery is assumed for these preliminary groups. -/

namespace EmbeddedSurfaces.PreliminarySpectrum
open Alexander Amalgam ProductRecognition RecognizedTower MarkedRecognition
universe u v w

variable {A K F : MarkedGroup.{u}}

def disk (A K : MarkedGroup.{u}) : MarkedGroup.{u} :=
  ⟨Disk.Pushout A.mark K.mark,Disk.marking A.mark K.mark⟩

def rim (A K : MarkedGroup.{u}) (h : A.carrier) (hc : Commute A.mark.meridian h) : MarkedGroup.{u} where
  carrier := Rim.Pushout A.mark K.mark h hc
  mark :=
    { character := (Rim.marking A.mark K.mark h hc).character
      meridian := coreMeridian A.mark K.mark h hc
      positive := (congrArg (Rim.marking A.mark K.mark h hc).character
        (ConcreteRimStep.meridian_identification A.mark K.mark (MonoidHom.id _) h hc)).trans
          (Rim.marking A.mark K.mark h hc).positive }

/-- A knot factor with abelian centralizers of nonidentity elements
cannot by itself realize a marked pair. -/
theorem absent_in_knot (h : ∀ k : K.carrier, k ≠ 1 → ∀ x y : K.carrier,
    Commute x k → Commute y k → Commute x y) : Absent K F := by
  intro C u hr
  obtain ⟨x,_,hne,hc⟩ := hr.centralizer
  obtain ⟨s,t,hn⟩ := hr.nonabelian
  apply hn
  apply (commute_map_iff C.subtype_injective).mp
  exact h x hne _ _ (Subgroup.mem_centralizer_singleton_iff.mp (hc ▸ s.property))
    (Subgroup.mem_centralizer_singleton_iff.mp (hc ▸ t.property))

/-- A meridian-only amalgam introduces no new nonmetabelian label.
The integral character is injective on the common meridian subgroup, so
a nontrivial element of the derived group cannot fix a dart. -/
theorem absent_in_disk (nonmeta : ∃ s t : commutator F.carrier, ¬Commute s t)
    (old : Absent A F) (knot : Absent K F) : Absent (disk A K) F := by
  let l := powers A.mark
  let j := powers K.mark
  let i := left l j
  let k := right l j
  let diag := Disk.diagram A.mark K.mark
  have hl : Function.Injective l := (show Function.LeftInverse A.mark.character l from character_powers _).injective
  have hj : Function.Injective j := (show Function.LeftInverse K.mark.character j from character_powers _).injective
  let T := Segment.tree l j hl hj
  intro C u hr
  obtain ⟨q,hq|hq⟩ := TreeClassification.localizes T hr nonmeta i.range k.range (i.comp l).range
    (Segment.vertex_stabilizer l j hl hj) (Segment.dart_stabilizer l j hl hj)
    (fun _ ⟨s,hs⟩ _ ⟨t,ht⟩ => hs ▸ ht ▸ (Commute.all s t).map _) (fun x he hd hne => by
      obtain ⟨s,rfl⟩ := he
      have hx := Group.Abelianization.commutator_le_ker (disk A K).mark.character hd
      have heq : A.mark.character (l s) = 1 := by
        exact (diag.p_character (i (l s))).trans hx
      have hs1 := (character_powers A.mark s).symm.trans heq
      exact (hne (hs1 ▸ (i.comp l).map_one)).elim)
  · apply old _ _ ((hr.conjugate q⁻¹).in_retract i (Disk.toOld A.mark K.mark)
      (retract_left _ _ _ _) (unconjugate_le hq))
  · have hmark : (disk A K).mark.meridian = k K.mark.meridian := diag.j_meridian.symm
    apply knot _ _ ((hmark ▸ hr.conjugate q⁻¹).in_retract k diag.q diag.qj_id (unconjugate_le hq))

/-- A group-only preliminary history covers the meridian disk amalgams
and vertical surgeries of v2 even when the push-off is not yet injective.
Only local conditions on the surgery groups are recorded. -/
inductive Preparation (base : MarkedGroup.{u}) : MarkedGroup.{u} → List MarkedGroup.{u} → Type (u+1) where
  | start : Preparation base base []
  | disk {old labels} (P : Preparation base old labels) (k : MarkedGroup.{u})
      (centralizers : ∀ w : k.carrier, w ≠ 1 → ∀ s t : k.carrier,
        Commute s w → Commute t w → Commute s t) : Preparation base (PreliminarySpectrum.disk old k) labels
  | rim {old labels} (P : Preparation base old labels) (k : MarkedGroup.{u}) (h : old.carrier)
      (hc : Commute old.mark.meridian h)
      (hyp : Conditions (K := k.carrier) old.mark h hc) :
      Preparation base (PreliminarySpectrum.rim old k h hc) (k :: labels)

def Different (A K : MarkedGroup.{u}) :=
  ¬∃ e : A.carrier ≃* K.carrier, e A.mark.meridian = K.mark.meridian

/-- The preliminary spectrum contains no nonmetabelian label distinct
from all preceding rim-surgery labels and absent from the initial group.
There is no restriction on repeats among the disk knot labels. -/
theorem Preparation.absent {seed old : MarkedGroup.{u}} {labels : List MarkedGroup.{u}}
    (H : Preparation seed old labels) (nonmeta : ∃ s t : commutator F.carrier, ¬Commute s t)
    (initial : Absent seed F) (unused : ∀ k ∈ labels, Different k F) : Absent old F := by
  induction H with
  | start => exact initial
  | disk history k cent ih => exact absent_in_disk nonmeta (ih unused) (absent_in_knot cent)
  | rim history k h hc hyp ih =>
    intro C u hr
    obtain ⟨q,_,hr'⟩ := inherit_distinct hyp nonmeta (unused k (by simp)) hr
    exact ih (fun k hk => unused k (List.mem_cons_of_mem _ hk)) _ _ hr'

/-- The infinite cyclic meridian group has abelian centralizers. -/
theorem absent_in_abelian (A F : MarkedGroup.{u}) (abel : ∀ s t : A.carrier, Commute s t) : Absent A F :=
  absent_in_knot (fun _ _ s t _ _ => abel s t)

variable {P : Type v} [Group P] {I : Type w}
  {origin : MarkedGroup.{u}} {seed final : State.{u} P} {pre : List MarkedGroup.{u}}
  {labels : I → MarkedGroup.{u}} {records : List (I × P)}

/-- Combining the preliminary disk/vertical history with the filling
history eliminates seed label absence when the initial group is abelian.
Injectivity of the developed surface push-off is needed only after
completion of the preliminary stage. -/
theorem recover_after_preparation (prep : Preparation origin seed.toMarkedGroup pre)
    (abel : ∀ x y : origin.carrier, Commute x y)
    (H : History seed labels final records) (pairwise : DistinctLabels labels)
    (nonmeta : ∀ i, ∃ s t : commutator (labels i).carrier, ¬Commute s t)
    (disjoint : ∀ i k, k ∈ pre → Different k (labels i))
    (injective : Function.Injective seed.pushOff) (f : P ≃* P)
    (g : final.carrier ≃* final.carrier) (hg : g final.mark.meridian = final.mark.meridian)
    (hfg : ∀ x, g (final.pushOff x) = final.pushOff (f x))
    {i : I} {d : P} (hrec : (i,d) ∈ records) :
    ∃ z : P, f d = MulAut.conj z d ∨ f d = MulAut.conj z d⁻¹ :=
  H.recover pairwise (fun i => prep.absent (nonmeta i) (absent_in_abelian _ _ abel) (disjoint i))
    injective f g hg hfg hrec

end EmbeddedSurfaces.PreliminarySpectrum

#print axioms EmbeddedSurfaces.PreliminarySpectrum.absent_in_knot
#print axioms EmbeddedSurfaces.PreliminarySpectrum.absent_in_disk
#print axioms EmbeddedSurfaces.PreliminarySpectrum.Preparation.absent
#print axioms EmbeddedSurfaces.PreliminarySpectrum.recover_after_preparation
