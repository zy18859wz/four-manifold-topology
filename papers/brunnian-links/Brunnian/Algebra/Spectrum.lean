module

public import Brunnian.Algebra.Signed
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Bounds.Defs

/-!
# Recovering the exponent tuple

The input is an arbitrary isomorphism of first homology carrying one
spectrum onto the other. No preservation of meridians is assumed. The
visible axes are matched up to sign and with their exponents, then the
bijection is extended across the missing entries, all of which are one.
-/

@[expose] public section

noncomputable section

namespace Brunnian

variable {m : ℕ} {p q : Fin m → ℕ}

/-- The maximum over a visible signed coordinate. -/
theorem axisSpectrum_greatest (i : Fin m) (hi : 2 ≤ p i) :
    IsGreatest {d | axisSpectrum p (axisClass i) d} (p i) := by
  refine ⟨(axisSpectrum_at_axisClass i).mpr ⟨hi, dvd_refl _⟩, ?_⟩
  intro d hd
  exact Nat.le_of_dvd (by omega) ((axisSpectrum_at_axisClass i).mp hd).2

/-- Exactly the entries equal to one are invisible. -/
theorem axisSpectrum_unseen_iff (i : Fin m) (hi : 0 < p i) :
    (¬ ∃ d, axisSpectrum p (axisClass i) d) ↔ p i = 1 := by
  constructor
  · intro h
    have hn : ¬2 ≤ p i := fun h₂ => h ⟨p i, (axisSpectrum_greatest i h₂).1⟩
    omega
  · rintro he ⟨d, hd⟩
    obtain ⟨hd₂, hdiv⟩ := (axisSpectrum_at_axisClass i).mp hd
    have := Nat.le_of_dvd hi hdiv
    omega

private theorem match_visible_axis (hq : ∀ i, 0 < q i)
    (e : MulAut (Group.Abelianization (FreeGroup (Fin m))))
    (h : ∀ v d, axisSpectrum p v d ↔ axisSpectrum q (e v) d)
    (i : {i // 2 ≤ p i}) :
    ∃ j : {j // 2 ≤ q j}, Signed (e (axisClass i)) (axisClass j) ∧ q j = p i := by
  obtain ⟨hd, j, hs, hpq⟩ := (h _ _).mp (axisSpectrum_greatest i.val i.property).1
  have hj := hd.trans (Nat.le_of_dvd (hq j) hpq)
  have hb : axisSpectrum p (axisClass i) (q j) :=
    (h _ _).mpr ⟨hj, j, hs, dvd_refl _⟩
  have hqp := ((axisSpectrum_at_axisClass i.val).mp hb).2
  exact ⟨⟨j, hj⟩, hs, Nat.dvd_antisymm hqp hpq⟩

/-- Visible axes are permuted with signs. The permutation of entries equal
to one is immaterial and makes no claim about their homology images. -/
theorem axisSpectrum_permutation_signed (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (e : MulAut (Group.Abelianization (FreeGroup (Fin m))))
    (h : ∀ v d, axisSpectrum p v d ↔ axisSpectrum q (e v) d) :
    ∃ σ : Equiv.Perm (Fin m), (∀ i, q (σ i) = p i) ∧
      ∀ i, 2 ≤ p i → Signed (e (axisClass i)) (axisClass (σ i)) := by
  have h' : ∀ v d, axisSpectrum q v d ↔ axisSpectrum p (e.symm v) d := by
    intro v d
    simpa only [e.apply_symm_apply] using (h (e.symm v) d).symm
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (match_visible_axis hq e h)
  have hinj : Function.Injective f := by
    intro i j hij
    have hsj := (hf j).1
    rw [← hij] at hsj
    exact Subtype.ext (signed_axisClass_iff.mp ((Signed.map_iff e).mp ((hf i).1.trans hsj.symm)))
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨i, hs, _⟩ := match_visible_axis hp e.symm h' j
    have hsj : Signed (e (axisClass i)) (axisClass j) := by
      simpa only [e.apply_symm_apply] using hs.symm.map e
    exact ⟨i, Subtype.ext (signed_axisClass_iff.mp ((hf i).1.symm.trans hsj))⟩
  let τ := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨τ.extendSubtype, ?_, ?_⟩
  · intro i
    by_cases hi : 2 ≤ p i
    · rw [Equiv.extendSubtype_apply_of_mem τ i hi]
      exact (hf ⟨i, hi⟩).2
    · have hn : ¬2 ≤ q (τ.extendSubtype i) := τ.extendSubtype_not_mem i hi
      have := hq (τ.extendSubtype i)
      have := hp i
      omega
  · intro i hi
    rw [Equiv.extendSubtype_apply_of_mem τ i hi]
    exact (hf ⟨i, hi⟩).1

/-- Theorem B's recovery step, including multiplicities and missing ones. -/
theorem axisSpectrum_permutation (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (e : MulAut (Group.Abelianization (FreeGroup (Fin m))))
    (h : ∀ v d, axisSpectrum p v d ↔ axisSpectrum q (e v) d) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, q (σ i) = p i := by
  obtain ⟨σ, he, _⟩ := axisSpectrum_permutation_signed hp hq e h
  exact ⟨σ, he⟩

/-- A classification of these *spectra* up to isomorphism. The converse
uses a basis permutation and asserts nothing about realizing it geometrically. -/
theorem axisSpectrum_congr_iff (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    (∃ e : MulAut (Group.Abelianization (FreeGroup (Fin m))),
      ∀ v d, axisSpectrum p v d ↔ axisSpectrum q (e v) d) ↔
      ∃ σ : Equiv.Perm (Fin m), ∀ i, q (σ i) = p i := by
  constructor
  · rintro ⟨e, h⟩
    exact axisSpectrum_permutation hp hq e h
  · rintro ⟨σ, he⟩
    let e := (FreeGroup.freeGroupCongr σ).abelianizationCongr
    have hb : ∀ i, e (axisClass i) = axisClass (σ i) := fun _ => rfl
    refine ⟨e, fun v d => ⟨?_, ?_⟩⟩
    · rintro ⟨hd, i, hs, hdiv⟩
      refine ⟨hd, σ i, ?_, by rw [he]; exact hdiv⟩
      exact (hb i) ▸ hs.map e
    · rintro ⟨hd, j, hs, hdiv⟩
      obtain ⟨i, rfl⟩ := σ.surjective j
      rw [he] at hdiv
      refine ⟨hd, i, (Signed.map_iff e).mp ?_, hdiv⟩
      rw [hb]
      exact hs

/-- The family `(n + 2, 1, …, 1)`, indexed starting at zero. -/
def axisFamily (m n : ℕ) (i : Fin m) : ℕ := if i.val = 0 then n + 2 else 1

theorem axisFamily_pos (m n : ℕ) (i : Fin m) : 0 < axisFamily m n i := by
  unfold axisFamily
  split <;> omega

theorem axisFamily_eq_of_perm {a b : ℕ} (hm : 2 ≤ m) (σ : Equiv.Perm (Fin m))
    (h : ∀ i, axisFamily m b (σ i) = axisFamily m a i) : a = b := by
  let i : Fin m := ⟨0, by omega⟩
  have hi : axisFamily m b (σ i) = a + 2 := h i
  unfold axisFamily at hi
  split at hi <;> omega

theorem axisFamily_pairwise (hm : 2 ≤ m) :
    Pairwise fun a b : ℕ => ¬ ∃ e : MulAut (Group.Abelianization (FreeGroup (Fin m))),
      ∀ v d, axisSpectrum (axisFamily m a) v d ↔ axisSpectrum (axisFamily m b) (e v) d := by
  rintro a b hne ⟨e, h⟩
  obtain ⟨σ, he⟩ := axisSpectrum_permutation (axisFamily_pos _ _) (axisFamily_pos _ _) e h
  exact hne (axisFamily_eq_of_perm hm σ he)

/-- For a constant prime tuple, the only second coordinate is that prime. -/
theorem axisSpectrum_prime_iff {r d : ℕ} (hr : r.Prime)
    (v : Group.Abelianization (FreeGroup (Fin m))) :
    axisSpectrum (fun _ => r) v d ↔ d = r ∧ ∃ i, Signed v (axisClass i) := by
  constructor
  · rintro ⟨hd, i, hs, hdiv⟩
    exact ⟨(hr.eq_one_or_self_of_dvd d hdiv).resolve_left (by omega), i, hs⟩
  · rintro ⟨rfl, i, hs⟩
    exact ⟨hr.two_le, i, hs, dvd_refl _⟩

/-- The prime obstruction works even without any hypothesis on the map of
homology sets. Interchanging the primes gives the other direction. -/
theorem axisSpectrum_prime_noninclusion {r s : ℕ} (hm : 2 ≤ m)
    (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (e : Group.Abelianization (FreeGroup (Fin m)) → Group.Abelianization (FreeGroup (Fin m))) :
    ¬ ∀ v d, axisSpectrum (fun _ => r) v d → axisSpectrum (fun _ => s) (e v) d := by
  intro h
  let i : Fin m := ⟨0, by omega⟩
  have ht := h (axisClass i) r ⟨hr.two_le, i, Signed.refl _, dvd_refl _⟩
  exact hrs ((axisSpectrum_prime_iff hs _).mp ht).1

end Brunnian
