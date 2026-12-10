import FiniteDiskTorsion
import PreliminarySpectrum

/-! Separate an arbitrary distinguished disk factor as a positive-meridian
binary amalgam. Induction on the number of disk factors then excludes
every nonmetabelian label absent from each component. -/
noncomputable section
namespace EmbeddedSurfaces.FiniteDiskAbsence
open Monoid Monoid.PushoutI Amalgam Alexander RecognizedTower PreliminarySpectrum
universe u v
variable {I : Type v} {K : I → Type (max u v)} [∀ j, Group (K j)]
  (a : ∀ j, Marking (K j)) (i : I)
open SeedDiskCentralizer (Ambient)
abbrev Tail (i : I) := {j : I // j ≠ i}
abbrev tail (j : Tail i) := a j.val
abbrev tailMark := SeedDiskCentralizer.marking (tail a i)
private abbrev L := powers (a i)
private abbrev R := powers (tailMark a i)

private theorem tail_powers (z : Multiplicative ℤ) :
    R a i z = base (SeedDiskCentralizer.edge (tail a i)) z := by
  change (base (SeedDiskCentralizer.edge (tail a i)) (Multiplicative.ofAdd 1)) ^ z.toAdd = _
  rw [←map_zpow]
  exact congrArg _ (MonoidHom.apply_mint _ (MonoidHom.id (Multiplicative ℤ)) z).symm

abbrev Binary := Disk.Pushout (a i) (tailMark a i)

private def send (j : I) : K j →* Binary a i := by
  classical
  exact if h : j=i then h ▸ left (L a i) (R a i) else
    (right (L a i) (R a i)).comp (of (φ := SeedDiskCentralizer.edge (tail a i)) ⟨j,h⟩)

private theorem send_here : send a i i = left (L a i) (R a i) := by classical simp [send]
private theorem send_other {j : I} (h : j ≠ i) :
    send a i j = (right (L a i) (R a i)).comp (of (φ := SeedDiskCentralizer.edge (tail a i)) ⟨j,h⟩) := by
  classical simp [send,h]

private def separate : Ambient a →* Binary a i :=
  PushoutI.lift (send a i) ((left (L a i) (R a i)).comp (L a i)) (by
    intro j; by_cases h : j=i
    · subst j; rw [send_here]
    · rw [send_other a i h]
      apply MonoidHom.ext; intro z
      change right (L a i) (R a i) (of (φ := SeedDiskCentralizer.edge (tail a i))
        ⟨j,h⟩ (SeedDiskCentralizer.edge (tail a i) ⟨j,h⟩ z)) = left _ _ (L a i z)
      rw [of_apply_eq_base,←tail_powers]
      exact (edge_identification _ _ _).symm)

private def gatherTail : Ambient (tail a i) →* Ambient a :=
  PushoutI.lift (fun j => of (φ := SeedDiskCentralizer.edge a) j.val) (base _)
    (fun j => of_comp_eq_base j.val)

private def gather : Binary a i →* Ambient a :=
  Amalgam.lift (L a i) (R a i) (of (φ := SeedDiskCentralizer.edge a) i) (gatherTail a i) (by
    apply MonoidHom.ext; intro z
    change of (φ := SeedDiskCentralizer.edge a) i (SeedDiskCentralizer.edge a i z) = gatherTail a i (R a i z)
    rw [of_apply_eq_base,tail_powers]
    exact (lift_base (φ := SeedDiskCentralizer.edge (tail a i))
      (fun j => of (φ := SeedDiskCentralizer.edge a) j.val) _ (fun j => of_comp_eq_base j.val) z).symm)

private theorem leftInverse : Function.LeftInverse (gather a i) (separate a i) := by
  have he : (gather a i).comp (separate a i) = MonoidHom.id _ := by
    let _ : Nonempty I := ⟨i⟩
    apply PushoutI.hom_ext_nonempty
    intro j; apply MonoidHom.ext; intro x
    by_cases h : j=i
    · subst j; simp [separate,send_here,gather]
    · simp [separate,send_other a i h,gather,gatherTail]
  exact DFunLike.congr_fun he

private theorem rightInverse : Function.RightInverse (gather a i) (separate a i) := by
  have ht : (separate a i).comp (gatherTail a i) = right (L a i) (R a i) := by
    apply PushoutI.hom_ext
    · rintro ⟨j,h⟩; apply MonoidHom.ext; intro x
      simp [separate,gatherTail,send_other a i h]
    · apply MonoidHom.ext; intro z
      change separate a i (gatherTail a i (base _ z)) = right _ _ (base _ z)
      have hb : gatherTail a i (base _ z) = base (SeedDiskCentralizer.edge a) z :=
        lift_base (φ := SeedDiskCentralizer.edge (tail a i)) (fun j => of (φ := SeedDiskCentralizer.edge a) j.val) _ _ z
      rw [hb]
      rw [show separate a i (base _ z) = left (L a i) (R a i) (L a i z) by exact lift_base (φ := SeedDiskCentralizer.edge a) (send a i) ((left (L a i) (R a i)).comp (L a i)) _ z]
      rw [edge_identification,tail_powers]
  have he : (separate a i).comp (gather a i) = MonoidHom.id _ := by
    apply PushoutI.hom_ext_nonempty
    rintro (_|_) <;> apply MonoidHom.ext <;> intro x
    · change separate a i (gather a i (left _ _ x)) = left _ _ x
      simp [separate,gather,send_here]
    · change separate a i (gather a i (right _ _ x)) = right _ _ x
      rw [gather,Amalgam.lift_right]
      exact DFunLike.congr_fun ht x
  exact DFunLike.congr_fun he

/-- Separate any one factor, using its original meridian homomorphism on the
left and the positive meridian of the remaining indexed amalgam on the right. -/
def splitAt : Ambient a ≃* Disk.Pushout (a i) (tailMark a i) where
  __ := separate a i
  invFun := gather a i
  left_inv := leftInverse a i
  right_inv := rightInverse a i

theorem splitAt_here (x : K i) :
    splitAt a i (of (φ := SeedDiskCentralizer.edge a) i x) = left (powers (a i)) (powers (tailMark a i)) x := by
  change separate a i (of (φ := SeedDiskCentralizer.edge a) i x) = _; simp [separate,send_here]

theorem splitAt_other {j : I} (h : j ≠ i) (x : K j) :
    splitAt a i (of (φ := SeedDiskCentralizer.edge a) j x) = right (powers (a i)) (powers (tailMark a i))
      (of (φ := SeedDiskCentralizer.edge (tail a i)) ⟨j,h⟩ x) := by
  change separate a i (of (φ := SeedDiskCentralizer.edge a) j x) = _; simp [separate,send_other a i h]

theorem splitAt_meridian : splitAt a i (SeedDiskCentralizer.μ a) =
    (Disk.marking (a i) (tailMark a i)).meridian := by
  change separate a i (base _ (Multiplicative.ofAdd 1)) = left _ _ (a i).meridian
  simp [separate,L]

/-- The inclusion of the entire complementary subfamily. -/
def includeTail : Ambient (tail a i) →* Ambient a := gatherTail a i

theorem splitAt_tail (x : Ambient (tail a i)) :
    splitAt a i (includeTail a i x) = right (powers (a i)) (powers (tailMark a i)) x := by
  have h := rightInverse a i (right (L a i) (R a i) x)
  change separate a i (gather a i (right _ _ x)) = _ at h
  rw [gather,Amalgam.lift_right] at h
  exact h

private theorem indexed_character (j : I) (x : K j) :
    (SeedDiskCentralizer.marking a).character (of (φ := SeedDiskCentralizer.edge a) j x) = (a j).character x :=
  lift_of (φ := SeedDiskCentralizer.edge a) (fun j => (a j).character) _ (fun j => MonoidHom.ext (character_powers (a j))) x

/-- The splitting also preserves the entire signed integer character. -/
theorem splitAt_character :
    (Disk.marking (a i) (tailMark a i)).character.comp (splitAt a i).toMonoidHom =
      (SeedDiskCentralizer.marking a).character := by
  let d := Disk.diagram (a i) (tailMark a i)
  let _ : Nonempty I := ⟨i⟩
  apply PushoutI.hom_ext_nonempty
  intro j; apply MonoidHom.ext; intro x
  change (Disk.marking (a i) (tailMark a i)).character (splitAt a i (of j x)) =
    (SeedDiskCentralizer.marking a).character (of j x)
  rw [indexed_character]
  by_cases h : j=i
  · subst j; rw [splitAt_here]
    exact (d.p_character (d.i x)).symm.trans (congrArg (a i).character (d.pi_id x))
  · rw [splitAt_other a i h]
    let y := of (φ := SeedDiskCentralizer.edge (tail a i)) ⟨j,h⟩ x
    exact (d.q_character (d.j y)).symm.trans ((congrArg (tailMark a i).character (d.qj_id y)).trans
      (indexed_character (tail a i) ⟨j,h⟩ x))

/-- Common meridian with its positive character on the full indexed product. -/
def socket : MarkedGroup.{max u v} := ⟨Ambient a,SeedDiskCentralizer.marking a⟩

private theorem empty_abelian [IsEmpty I] (x y : Ambient a) : Commute x y := by
  have onto : Function.Surjective (base (SeedDiskCentralizer.edge a)) := by
    intro z
    induction z using PushoutI.induction_on with
    | of j _ => exact False.elim (isEmptyElim j : False)
    | base c => exact ⟨c,rfl⟩
    | mul _ _ h k =>
      obtain ⟨c,rfl⟩ := h; obtain ⟨d,rfl⟩ := k; exact ⟨c*d,map_mul ..⟩
  obtain ⟨s,rfl⟩ := onto x; obtain ⟨t,rfl⟩ := onto y
  exact (Commute.all s t).map _

private theorem finite_absent {I : Type v} {K : I → Type (max u v)} [∀ j, Group (K j)]
    (a : ∀ j, Marking (K j)) [Fintype I] (F : MarkedGroup.{max u v})
    (nonmeta : ∃ s t : commutator F.carrier, ¬Commute s t)
    (factors : ∀ j, Absent (⟨K j,a j⟩ : MarkedGroup) F) : Absent (socket a) F := by
  classical
  cases isEmpty_or_nonempty I with
  | inl he =>
    exact absent_in_abelian _ _ (empty_abelian a)
  | inr he =>
    let i : I := he.some
    have ih := finite_absent (tail a i) F nonmeta (fun j => factors j.val)
    have hab : Absent (disk (⟨K i,a i⟩ : MarkedGroup) (socket (tail a i))) F :=
      absent_in_disk nonmeta (factors i) ih
    intro C u hr
    exact hab _ _ ((splitAt_meridian a i) ▸ hr.map (splitAt a i))
termination_by Fintype.card I
decreasing_by
  classical
  exact Fintype.card_subtype_lt (x := i) (by simp)

/-- All the factors may have different meridian markings. A finite common-meridian
amalgam introduces no nonmetabelian label absent in every factor. -/
theorem absent [Finite I] (F : MarkedGroup.{max u v})
    (nonmeta : ∃ s t : commutator F.carrier, ¬Commute s t)
    (factors : ∀ j, Absent (⟨K j,a j⟩ : MarkedGroup) F) : Absent (socket a) F := by
  letI := Fintype.ofFinite I
  exact finite_absent a F nonmeta factors

/-- In particular disk surgery with groups having abelian centralizers of
nonidentity elements introduces no nonmetabelian label. -/
theorem absent_of_abelian_centralizers [Finite I] (F : MarkedGroup.{max u v})
    (nonmeta : ∃ s t : commutator F.carrier, ¬Commute s t)
    (centralizers : ∀ j, ∀ x : K j, x ≠ 1 → ∀ y z : K j, Commute y x → Commute z x → Commute y z) :
    Absent (socket a) F :=
  absent a F nonmeta fun j => absent_in_knot (centralizers j)

#print axioms splitAt
#print axioms splitAt_here
#print axioms splitAt_other
#print axioms splitAt_tail
#print axioms splitAt_character
#print axioms splitAt_meridian
#print axioms absent
#print axioms absent_of_abelian_centralizers
end EmbeddedSurfaces.FiniteDiskAbsence
