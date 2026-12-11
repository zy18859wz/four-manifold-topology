import SurfaceConcordance.ConcatTrack
import SurfaceConcordance.ConcatInclusion

/-! The middle time slice is embedded. Consequently the ordered pairs of the
concatenated map are separated into two clopen subsets by target time. -/
noncomputable section
namespace SurfaceConcordance.Concat
open Set Topology
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  {F₀ F₁ F₂ : C(S,X)} (A : Track F₀ F₁) (B : Track F₁ F₂)

theorem low_of_map_low (x : S × I) (h : (concatMap A B x).2 < mid) : x.2 ≤ mid := by
  by_contra! gt
  rw [map_on_high _ _ _ gt.le] at h
  exact (high_ge _).not_gt h
theorem high_of_map_high (x : S × I) (h : mid < (concatMap A B x).2) : mid ≤ x.2 := by
  by_contra! lt
  rw [map_on_low _ _ _ lt.le] at h
  exact (low_le _).not_gt h

theorem seam (x : S × I) (h : (concatMap A B x).2 = mid) :
    x.2 = mid ∧ (concatMap A B x).1 = F₁ x.1 := by
  rcases le_total x.2 mid with e|e
  · rw [map_on_low _ _ _ e] at h ⊢
    have hout : (A.map (timeMap unlow x)).2 = 1 := low_inj h
    have ht : unlow x.2 = 1 := by
      by_contra ne
      exact (track_lt_top A (timeMap unlow x)
        (lt_of_le_of_ne (unlow x.2).property.2 ne)).ne hout
    have eq := low_unlow e
    rw [ht] at eq
    refine ⟨eq.symm,?_⟩
    change (A.map (x.1,unlow x.2)).1 = _
    rw [ht,A.top.self_of_nhds x.1]
  · rw [map_on_high _ _ _ e] at h ⊢
    have hout : (B.map (timeMap unhigh x)).2 = 0 := high_inj (h.trans join_eq)
    have ht : unhigh x.2 = 0 := by
      by_contra ne
      exact (track_gt_bottom B (timeMap unhigh x)
        (unitInterval.pos_iff_ne_zero.mpr ne)).ne' hout
    have eq := high_unhigh e
    rw [ht] at eq
    refine ⟨eq.symm.trans join_eq.symm,?_⟩
    change (B.map (x.1,unhigh x.2)).1 = _
    rw [ht,B.bottom.self_of_nhds x.1]

def pairTime (z : OrderedDouble (concat A B).map) := (concatMap A B z.val.1).2

theorem continuous_pairTime : Continuous (pairTime A B) :=
  continuous_snd.comp ((concatMap A B).continuous.comp (continuous_fst.comp continuous_subtype_val))

theorem no_seam (hi : Function.Injective F₁) (z : OrderedDouble (concat A B).map) :
    pairTime A B z ≠ mid := by
  intro he
  have hxy : concatMap A B z.val.1 = concatMap A B z.val.2 := z.property.2
  obtain ⟨tm,sp⟩ := seam A B z.val.1 he
  obtain ⟨tm',sp'⟩ := seam A B z.val.2 ((congrArg Prod.snd hxy).symm.trans he)
  exact z.property.1 (Prod.ext (hi (sp.symm.trans ((congrArg Prod.fst hxy).trans sp')))
    (tm.trans tm'.symm))

def pairLow (z : OrderedDouble A.map) : OrderedDouble (concat A B).map :=
  ⟨(timeMap low z.val.1, timeMap low z.val.2),
    (timeMap_inj low_inj).ne z.property.1, by
      change concatMap A B (timeMap low z.val.1) = concatMap A B (timeMap low z.val.2)
      rw [map_low,map_low,z.property.2]⟩

def pairHigh (z : OrderedDouble B.map) : OrderedDouble (concat A B).map :=
  ⟨(timeMap high z.val.1, timeMap high z.val.2),
    (timeMap_inj high_inj).ne z.property.1, by
      change concatMap A B (timeMap high z.val.1) = concatMap A B (timeMap high z.val.2)
      rw [map_high,map_high,z.property.2]⟩

theorem embedding_low : IsEmbedding (pairLow A B) := by
  have h : IsEmbedding (timeMap (P := S) low) := IsEmbedding.of_leftInverse
    (f := timeMap unlow) (fun z => Prod.ext rfl (unlow_low _))
      (timeMap_cont unlow_cont) (timeMap_cont low_cont)
  apply (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal (p := fun z : (S × I) × (S × I) =>
    z.1 ≠ z.2 ∧ (concat A B).map z.1 = (concat A B).map z.2))).mp
  exact (h.prodMap h).comp IsEmbedding.subtypeVal

theorem embedding_high : IsEmbedding (pairHigh A B) := by
  have h : IsEmbedding (timeMap (P := S) high) := IsEmbedding.of_leftInverse
    (f := timeMap unhigh) (fun z => Prod.ext rfl (unhigh_high _))
      (timeMap_cont unhigh_cont) (timeMap_cont high_cont)
  apply (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal (p := fun z : (S × I) × (S × I) =>
    z.1 ≠ z.2 ∧ (concat A B).map z.1 = (concat A B).map z.2))).mp
  exact (h.prodMap h).comp IsEmbedding.subtypeVal

variable (hi : Function.Injective F₁)
include hi
theorem in_low (z : OrderedDouble (concat A B).map) :
    z ∈ range (pairLow A B) ↔ pairTime A B z < mid := by
  constructor
  · rintro ⟨x,rfl⟩
    refine lt_of_le_of_ne ?_ (no_seam A B hi _)
    change (concatMap A B (timeMap low x.val.1)).2 ≤ mid
    rw [map_low]
    exact low_le _
  · intro ht
    have e : concatMap A B z.val.1 = concatMap A B z.val.2 := z.property.2
    have ha := low_of_map_low A B z.val.1 ht
    have hb := low_of_map_low A B z.val.2 (by rw [← e]; exact ht)
    have ea : timeMap low (timeMap unlow z.val.1) = z.val.1 := Prod.ext rfl (low_unlow ha)
    have eb : timeMap low (timeMap unlow z.val.2) = z.val.2 := Prod.ext rfl (low_unlow hb)
    rw [map_on_low _ _ _ ha,map_on_low _ _ _ hb] at e
    have ne : timeMap unlow z.val.1 ≠ timeMap unlow z.val.2 :=
      fun h => z.property.1 (ea.symm.trans ((congrArg (timeMap low) h).trans eb))
    exact ⟨⟨(timeMap unlow z.val.1,timeMap unlow z.val.2),ne,timeMap_inj low_inj e⟩,Subtype.ext (Prod.ext ea eb)⟩

theorem in_high (z : OrderedDouble (concat A B).map) :
    z ∈ range (pairHigh A B) ↔ mid < pairTime A B z := by
  constructor
  · rintro ⟨x,rfl⟩
    refine lt_of_le_of_ne ?_ (no_seam A B hi _).symm
    change mid ≤ (concatMap A B (timeMap high x.val.1)).2
    rw [map_high]
    exact high_ge _
  · intro ht
    have e : concatMap A B z.val.1 = concatMap A B z.val.2 := z.property.2
    have ha := high_of_map_high A B z.val.1 ht
    have hb := high_of_map_high A B z.val.2 (by rw [← e]; exact ht)
    have ea : timeMap high (timeMap unhigh z.val.1) = z.val.1 := Prod.ext rfl (high_unhigh ha)
    have eb : timeMap high (timeMap unhigh z.val.2) = z.val.2 := Prod.ext rfl (high_unhigh hb)
    rw [map_on_high _ _ _ ha,map_on_high _ _ _ hb] at e
    have ne : timeMap unhigh z.val.1 ≠ timeMap unhigh z.val.2 :=
      fun h => z.property.1 (ea.symm.trans ((congrArg (timeMap high) h).trans eb))
    exact ⟨⟨(timeMap unhigh z.val.1,timeMap unhigh z.val.2),ne,timeMap_inj high_inj e⟩,Subtype.ext (Prod.ext ea eb)⟩

theorem partition (z : OrderedDouble (concat A B).map) :
    z ∈ range (pairLow A B) ↔ z ∉ range (pairHigh A B) := by
  rw [in_low A B hi,in_high A B hi,not_lt]
  exact ⟨le_of_lt, fun le => lt_of_le_of_ne le (no_seam A B hi z)⟩

theorem open_low : IsOpen (range (pairLow A B)) := by
  rw [show range (pairLow A B) = {z | pairTime A B z < mid} from Set.ext (in_low A B hi)]
  exact isOpen_lt (continuous_pairTime A B) continuous_const
theorem open_high : IsOpen (range (pairHigh A B)) := by
  rw [show range (pairHigh A B) = {z | mid < pairTime A B z} from Set.ext (in_high A B hi)]
  exact isOpen_lt continuous_const (continuous_pairTime A B)

def left (hi : Function.Injective F₁) : Inclusion A.map (concat A B).map where
  pair := pairLow A B
  embedding := embedding_low A B
  clopen := ⟨by rw [show range (pairLow A B) = (range (pairHigh A B))ᶜ from
                    Set.ext (partition A B hi)]
                exact (open_high A B hi).isClosed_compl,
    open_low A B hi⟩
  swap _ := rfl

def right (hi : Function.Injective F₁) : Inclusion B.map (concat A B).map where
  pair := pairHigh A B
  embedding := embedding_high A B
  clopen := ⟨by
    have e : range (pairLow A B) = (range (pairHigh A B))ᶜ := Set.ext (partition A B hi)
    have h := (open_low A B hi).isClosed_compl
    rwa [e,compl_compl] at h,
    open_high A B hi⟩
  swap _ := rfl

end SurfaceConcordance.Concat
