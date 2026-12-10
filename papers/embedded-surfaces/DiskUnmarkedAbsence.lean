import FiniteDiskAbsence
import IntrinsicSpectrum

/-! In a finite amalgam of knot groups along a common meridian, every
meridian marking excludes every nonmetabelian quotient label, provided
nontrivial elements have abelian centralizer in each knot factor. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.DiskUnmarkedAbsence
open Alexander Amalgam RecognizedTower PreliminarySpectrum MarkedRecognition
universe u
variable {G H : Type u} [Group G] [Group H] {F : MarkedGroup.{u}}

/-- Exclusion for all possible ambient marks. -/
def All (G : Type u) [Group G] (F : MarkedGroup.{u}) : Prop :=
  ∀ (μ : G) (C : Subgroup G) (u : C), ¬ Realizes μ F.mark.meridian C u

theorem pull (e : G ≃* H) (absence : All H F) : All G F :=
  fun _ _ _ h => absence _ _ _ (h.map e)

theorem of_centralizers (cent : ∀ w : G, w≠1 → ∀ a b : G, Commute a w → Commute b w → Commute a b) :
    All G F := by
  intro μ C u h
  obtain ⟨w,_,hn,rfl⟩ := h.centralizer
  obtain ⟨s,t,no⟩ := h.nonabelian
  exact no ((commute_map_iff (Subgroup.centralizer {w}).subtype_injective).mp
    (cent w hn _ _ (Subgroup.mem_centralizer_singleton_iff.mp s.property)
      (Subgroup.mem_centralizer_singleton_iff.mp t.property)))

theorem retract (i : G →* H) (r : H →* G) (ret : Function.LeftInverse r i)
    {μ : H} {C : Subgroup H} {u : C} (h : Realizes μ F.mark.meridian C u)
    (within : C ≤ i.range) (absence : All G F) : False := by
  obtain ⟨z,hz⟩ := within u.property
  have h' : Realizes (i z) F.mark.meridian C u :=
    {h with meridian := ⟨1, by simpa using hz.symm⟩}
  exact absence _ _ _ (h'.in_retract i r ret within)

theorem binary (A K : MarkedGroup.{u}) (nonmeta : ∃ s t : commutator F.carrier, ¬Commute s t)
    (old : All A.carrier F) (knot : All K.carrier F) : All (disk A K).carrier F := by
  let l := powers A.mark
  let j := powers K.mark
  let i := left l j
  let k := right l j
  let diag := Disk.diagram A.mark K.mark
  have hl : Function.Injective l := (show Function.LeftInverse A.mark.character l from character_powers _).injective
  have hj : Function.Injective j := (show Function.LeftInverse K.mark.character j from character_powers _).injective
  let T := Segment.tree l j hl hj
  intro μ C u hr
  obtain ⟨q,hq|hq⟩ := TreeClassification.localizes T hr nonmeta i.range k.range (i.comp l).range
    (Segment.vertex_stabilizer l j hl hj) (Segment.dart_stabilizer l j hl hj)
    (fun _ ⟨s,hs⟩ _ ⟨t,ht⟩ => hs ▸ ht ▸ (Commute.all s t).map _) (fun x he hd hne => by
      obtain ⟨s,rfl⟩ := he
      have hx := Group.Abelianization.commutator_le_ker (disk A K).mark.character hd
      have heq : A.mark.character (l s) = 1 := (diag.p_character (i (l s))).trans hx
      have hs1 := (character_powers A.mark s).symm.trans heq
      exact (hne (hs1 ▸ (i.comp l).map_one)).elim)
  · exact retract i diag.p diag.pi_id (hr.conjugate q⁻¹) (unconjugate_le hq) old
  · exact retract k diag.q diag.qj_id (hr.conjugate q⁻¹) (unconjugate_le hq) knot

open FiniteDiskAbsence SeedDiskCentralizer Monoid Monoid.PushoutI
private theorem finite_aux {I : Type u} {K : I → Type u} [∀ i,Group (K i)] [Fintype I]
    (a : ∀ i, Marking (K i)) (nonmeta : ∃ s t : commutator F.carrier, ¬Commute s t)
    (cent : ∀ i, ∀ w : K i, w≠1 → ∀ s t : K i, Commute s w → Commute t w → Commute s t) :
    All (Ambient a) F := by
  classical
  cases isEmpty_or_nonempty I with
  | inl he =>
    have onto : Function.Surjective (base (edge a)) := by
      intro z
      induction z using PushoutI.induction_on with
      | of j _ => exact False.elim (isEmptyElim j : False)
      | base c => exact ⟨c,rfl⟩
      | mul _ _ h k =>
        obtain ⟨c,rfl⟩ := h
        obtain ⟨d,rfl⟩ := k
        exact ⟨c*d,map_mul ..⟩
    apply of_centralizers
    intro _ _ s t _ _
    obtain ⟨s,rfl⟩ := onto s
    obtain ⟨t,rfl⟩ := onto t
    exact (Commute.all s t).map _
  | inr hn =>
    let i : I := hn.some
    have ih := finite_aux (tail a i) nonmeta (fun j => cent j.val)
    have hh : All (disk (⟨K i,a i⟩ : MarkedGroup) (socket (tail a i))).carrier F :=
      binary _ _ nonmeta (of_centralizers (cent i)) ih
    exact pull (splitAt a i) hh
termination_by Fintype.card I
decreasing_by
  classical
  exact Fintype.card_subtype_lt (x := i) (by simp)

theorem finite {I : Type u} {K : I → Type u} [∀ i, Group (K i)] [Finite I]
    (a : ∀ i, Marking (K i)) (nonmeta : ∃ s t : commutator F.carrier, ¬Commute s t)
    (cent : ∀ i, ∀ w : K i, w≠1 → ∀ s t : K i, Commute s w → Commute t w → Commute s t) :
    All (Ambient a) F := by
  letI := Fintype.ofFinite I
  exact finite_aux a nonmeta cent
end EmbeddedSurfaces.DiskUnmarkedAbsence
#print axioms EmbeddedSurfaces.DiskUnmarkedAbsence.finite
#print axioms EmbeddedSurfaces.DiskUnmarkedAbsence.binary
