module

public import Brunnian.Algebra.Words

/-!
# Homology classes up to sign

The account of first homology uses multiplicative notation on the
abelianization. A pair `{v, -v}` is therefore represented by `v` modulo
the equivalence relation `Signed`. This construction makes no primitivity
assumption. Primitivity is a separate condition in the surgery invariant.
-/

@[expose] public section

namespace Brunnian

variable {A B : Type*} [Group A] [Group B]

/-- Equality up to inversion. -/
def Signed (x y : A) : Prop := x = y ∨ x = y⁻¹

namespace Signed

variable {x y z : A}

@[refl] theorem refl (x : A) : Signed x x := Or.inl rfl

@[symm] theorem symm (h : Signed x y) : Signed y x := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, inv_inv])

theorem trans (h : Signed x y) (k : Signed y z) : Signed x z := by
  rcases h with rfl | h
  · exact k
  rcases k with k | k
  · exact Or.inr (by rw [h, k])
  · exact Or.inl (by rw [h, k, inv_inv])

theorem map {F : Type*} [FunLike F A B] [MonoidHomClass F A B]
    (h : Signed x y) (φ : F) : Signed (φ x) (φ y) := by
  rcases h with h | h
  · exact Or.inl (congrArg φ h)
  · exact Or.inr (by rw [h, map_inv])

@[simp] theorem map_iff (e : A ≃* B) : Signed (e x) (e y) ↔ Signed x y := by
  refine ⟨fun h => ?_, fun h => h.map e⟩
  simpa only [e.symm_apply_apply] using h.map e.symm

theorem equivalence (A : Type*) [Group A] : Equivalence (Signed (A := A)) :=
  ⟨refl, symm, trans⟩

theorem inv_left (h : Signed x y) : Signed x⁻¹ y :=
  trans (Or.inr rfl : Signed x⁻¹ x) h

theorem inv_right (h : Signed x y) : Signed x y⁻¹ := h.symm.inv_left.symm

end Signed

variable {m : ℕ}

/-- The `i`-th standard first-homology generator, in multiplicative notation. -/
abbrev axisClass (i : Fin m) : Group.Abelianization (FreeGroup (Fin m)) :=
  Group.Abelianization.of (FreeGroup.of i)

@[simp] theorem signed_axisClass_iff {i j : Fin m} : Signed (axisClass i) (axisClass j) ↔ i = j :=
  ⟨axisBasis_eq_of_signed, fun h => h ▸ Signed.refl _⟩

/-- Right side of the spectrum formula in Theorem 4.4, pulled back along
the quotient by sign. It is empty over an exponent equal to one. -/
def axisSpectrum (p : Fin m → ℕ) (v : Group.Abelianization (FreeGroup (Fin m)))
    (d : ℕ) : Prop :=
  2 ≤ d ∧ ∃ i, Signed v (Group.Abelianization.of (FreeGroup.of i)) ∧ d ∣ p i

variable {p : Fin m → ℕ} {v w : Group.Abelianization (FreeGroup (Fin m))} {d : ℕ}

theorem axisSpectrum.congr (h : axisSpectrum p v d) (hw : Signed v w) :
    axisSpectrum p w d := by
  obtain ⟨hd, i, hi, hdiv⟩ := h
  exact ⟨hd, i, hw.symm.trans hi, hdiv⟩

theorem axisSpectrum_signed_iff (h : Signed v w) :
    axisSpectrum p v d ↔ axisSpectrum p w d :=
  ⟨fun hv => hv.congr h, fun hw => hw.congr h.symm⟩

theorem axisSpectrum_iff_of_signed {i : Fin m} (hv : Signed v (axisClass i)) :
    axisSpectrum p v d ↔ 2 ≤ d ∧ d ∣ p i := by
  constructor
  · rintro ⟨hd, j, hj, hdiv⟩
    obtain rfl := signed_axisClass_iff.mp (hv.symm.trans hj)
    exact ⟨hd, hdiv⟩
  · rintro ⟨hd, hdiv⟩
    exact ⟨hd, i, hv, hdiv⟩

@[simp] theorem axisSpectrum_at_axisClass (i : Fin m) :
    axisSpectrum p (axisClass i) d ↔ 2 ≤ d ∧ d ∣ p i :=
  axisSpectrum_iff_of_signed (Signed.refl _)

end Brunnian
