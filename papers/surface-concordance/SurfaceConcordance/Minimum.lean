import Init.Data.List.Perm

/-! Finite counting used in the proof of the lower bound in section 7.3.
An entry records one sheet-exchanging circle, including an identity-labelled entry.
This file does not construct circles of tracks or identify a geometric minimum. -/

namespace SurfaceConcordance.Counting

variable {α : Type u} [DecidableEq α]

/-- Enumeration of the symmetric difference when each input is duplicate-free. -/
def differenceLabels (I J : List α) : List α :=
  I.filter (fun d => decide (d ∉ J)) ++ J.filter (fun d => decide (d ∉ I))

theorem mem_differenceLabels {d : α} {I J : List α} :
    d ∈ differenceLabels I J ↔ (d ∈ I ∧ d ∉ J) ∨ (d ∈ J ∧ d ∉ I) := by
  simp [differenceLabels]

theorem nodup_differenceLabels {I J : List α} (hI : I.Nodup) (hJ : J.Nodup) :
    (differenceLabels I J).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hI.filter _, hJ.filter _, ?_⟩
  intro a ha b hb e
  subst b
  exact (of_decide_eq_true (List.mem_filter.mp ha).2) (List.mem_filter.mp hb).1

/-- When every one of a collection of distinct labels occurs oddly, there
are at least that many entries, including entries of every other label. -/
theorem length_le_of_odd_counts {β : Type v} [BEq β] [LawfulBEq β]
    (required circles : List β) (distinct : required.Nodup)
    (odd : ∀ d ∈ required, circles.count d % 2 = 1) :
    required.length ≤ circles.length := by
  apply distinct.length_le_of_subset
  intro d hd
  apply Classical.byContradiction
  intro hn
  have hzero := List.count_eq_zero_of_not_mem hn
  simpa [hzero] using odd d hd

/-- Counts with prescribed parity on all nonidentity coordinates.
The symbol `none` can occur arbitrarily many times. -/
def hasDifferenceParity (I J : List α) (circles : List (Option α)) : Prop :=
  ∀ d : α, circles.count (some d) % 2 = if d ∈ differenceLabels I J then 1 else 0

omit [DecidableEq α] in
private theorem some_nodup {L : List α} (h : L.Nodup) : (L.map some).Nodup :=
  h.map some (fun _ _ hne heq => hne (Option.some.inj heq))

/-- Exact minimum for finite lists of labels with prescribed parity. The attaining
list is explicit. In geometry the corresponding realization is a separate problem. -/
theorem minimum_length_differenceParity (I J : List α) (hI : I.Nodup) (hJ : J.Nodup) :
    (∃ circles, hasDifferenceParity I J circles ∧
      circles.length = (differenceLabels I J).length) ∧
    ∀ circles, hasDifferenceParity I J circles →
      (differenceLabels I J).length ≤ circles.length := by
  let L := differenceLabels I J
  have nd : (L.map some).Nodup := some_nodup (nodup_differenceLabels hI hJ)
  constructor
  · refine ⟨L.map some, ?_, List.length_map _⟩
    intro d
    change ((L.map some).count (some d)) % 2 = if d ∈ L then 1 else 0
    rw [nd.count]
    by_cases hd : d ∈ L <;> simp [hd]
  · intro circles h
    have bound := length_le_of_odd_counts (L.map some) circles nd (by
      intro e he
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
      simpa [L, hd] using h d)
    simpa [L] using bound

/-- Distinct required labels select distinct elements of the full set of circles,
even if finiteness is known only for circles with nonidentity labels. -/
theorem distinct_witnesses {β : Type v} {C : Type w} (required : List β)
    (distinct : required.Nodup) (label : C → β)
    (realized : ∀ d ∈ required, ∃ c, label c = d) :
    ∃ f : Fin required.length → C,
      (∀ i, label (f i) = required[i.val]) ∧
      ∀ i j, f i = f j → i = j := by
  let witnesses (i : Fin required.length) :=
    realized required[i.val] (List.getElem_mem i.isLt)
  refine ⟨fun i => Classical.choose (witnesses i), ?_, ?_⟩
  · exact fun i => Classical.choose_spec (witnesses i)
  · intro i j e
    apply Fin.ext
    apply distinct.eq_of_getElem_eq i.isLt j.isLt
    exact (Classical.choose_spec (witnesses i)).symm.trans
      ((congrArg label e).trans (Classical.choose_spec (witnesses j)))

end SurfaceConcordance.Counting
