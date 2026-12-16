module

public import Brunnian.Algebra.Axis
public import Brunnian.Algebra.Spectrum

/-!
# The algebraic part of the cyclic surgery calculation

Here we compute the image of the single-relation obstruction under
abelianization, with signs forgotten. The existential quantifier over
words is important. The result does not claim that every word with
a given abelianization kills the axis.
-/

@[expose] public section

noncomputable section

namespace Brunnian

variable {m d : ℕ} {p : Fin m → ℕ}

/-- The projected normal closure test gives exactly the proposed signed
spectrum. Passing this algebraic test is only one part of constructing
a framed geometric witness. -/
theorem axisSpectrum_iff_normalClosure (hm : 2 ≤ m) (hp : ∀ i, 0 < p i)
    (v : Group.Abelianization (FreeGroup (Fin m))) (d : ℕ) :
    axisSpectrum p v d ↔
      2 ≤ d ∧ ∃ y : FreeGroup (Fin m),
        (∃ a : MulAut (FreeGroup (Fin m)), ∃ i, a (FreeGroup.of i) = y) ∧
        Signed v (Group.Abelianization.of y) ∧
        axisWord p ∈ Subgroup.normalClosure {y ^ d} := by
  constructor
  · rintro ⟨hd, i, hs, hdiv⟩
    exact ⟨hd, FreeGroup.of i, ⟨1, i, rfl⟩, hs, axisWord_mem_normalClosure i hdiv⟩
  · rintro ⟨hd, y, hy, hs, hw⟩
    obtain ⟨i, hi, hdiv⟩ := axisWord_necessary hm hp hd hy hw
    exact ⟨hd, i, hs.trans hi, hdiv⟩

/-- In particular, the full class of the lifted axis in the group with
a meridian power killed is trivial exactly in the divisible case. -/
theorem axisWord_quotient_eq_one_iff (hm : 2 ≤ m) (hp : ∀ i, 0 < p i)
    (hd : 2 ≤ d) (i : Fin m) :
    QuotientGroup.mk' (Subgroup.normalClosure {FreeGroup.of i ^ d}) (axisWord p) = 1 ↔
      d ∣ p i :=
  (QuotientGroup.eq_one_iff _).trans (axisWord_mem_normalClosure_iff hm hp hd i)

/-- The same degree test holds on every sheet and with any basing.
The conjugating element is completely arbitrary. -/
theorem conjugated_axis_eq_one_iff (hm : 2 ≤ m) (hp : ∀ i, 0 < p i)
    (hd : 2 ≤ d) (i : Fin m) (g : FreeGroup (Fin m)) :
    QuotientGroup.mk' (Subgroup.normalClosure {FreeGroup.of i ^ d})
      (g * axisWord p * g⁻¹) = 1 ↔ d ∣ p i := by
  rw [map_mul, map_mul, map_inv, mul_inv_eq_one, ← axisWord_quotient_eq_one_iff hm hp hd i]
  simp

end Brunnian
