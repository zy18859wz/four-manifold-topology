module

public import Brunnian.Algebra.Affine
public import Brunnian.Algebra.Integral
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Which single power relations can kill the axis?

The proof of Theorem 4.4 uses complex affine maps. Let `u = [y]`, choose
`l(u) = 1` and let `t` be an integral perturbation vanishing on `u` and
detecting all basis vectors outside its span. For a primitive `d`-th root
`ζ` use the slope character `g ↦ ζ ^ l([g]) * 2 ^ t([g])`. It sends `y`
to `ζ`. The translation formula forces a powered meridian into its kernel.
The positive real factor then has to be trivial on that meridian, so its
class is `±u`. This replaces the union-of-hyperplanes step by a finite
integral separation argument.

Only the first-homology primitivity of `[y]` is needed in this part.
The free-basis hypothesis in the invariant implies it.
-/

noncomputable section

namespace Brunnian

variable {m d : ℕ} {p : Fin m → ℕ} {y : FreeGroup (Fin m)}

namespace AxisCharacter

def cls (g : FreeGroup (Fin m)) : FreeAbelianGroup (Fin m) :=
  Additive.ofMul (Group.Abelianization.of g)

@[simp] theorem cls_one : cls (1 : FreeGroup (Fin m)) = 0 := by
  rw [cls, map_one]
  rfl

@[simp] theorem cls_mul (a b : FreeGroup (Fin m)) : cls (a * b) = cls a + cls b := by
  unfold cls
  rw [map_mul]
  rfl

def twist (l t : FreeAbelianGroup (Fin m) →+ ℤ) (ζ η : ℂˣ) :
    FreeGroup (Fin m) →* ℂˣ where
  toFun g := ζ ^ l (cls g) * η ^ t (cls g)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add, mul_mul_mul_comm]

def two : ℂˣ := Units.mk0 2 two_ne_zero

theorem two_infinite_order (n : ℤ) (h : two ^ n = 1) : n = 0 := by
  have he := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) h
  simp only [Units.val_zpow_eq_zpow_val, Units.val_one, Complex.norm_zpow, norm_one] at he
  change ‖(2 : ℂ)‖ ^ n = 1 at he
  rw [Complex.norm_two] at he
  exact (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)).mp he

theorem twist_torsion {ζ : ℂˣ} (hζ : ζ ^ d = 1) (hd : 0 < d)
    {k : ℕ} (hk : 0 < k) {r s : ℤ} (h : (ζ ^ r * two ^ s) ^ k = 1) : s = 0 := by
  have h' : ((ζ ^ r * two ^ s) ^ d) ^ k = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, h, one_pow]
  have hz : (ζ ^ r) ^ d = 1 := by
    rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast, hζ, one_zpow]
  rw [mul_pow, hz, one_mul, ← pow_mul, ← zpow_natCast, ← zpow_mul] at h'
  have hn : ((d * k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hd hk).ne'
  exact (mul_eq_zero.mp (two_infinite_order _ h')).resolve_right hn

theorem signed_divisibility {χ : FreeGroup (Fin m) →* ℂˣ} (hy : IsPrimitiveRoot (χ y) d)
    {x : FreeGroup (Fin m)} {k : ℕ} (hx : χ x ^ k = 1)
    (hs : Group.Abelianization.of y = Group.Abelianization.of x ∨
      Group.Abelianization.of y = (Group.Abelianization.of x)⁻¹) : d ∣ k := by
  apply hy.dvd_of_pow_eq_one
  rcases hs with hs | hs
  · have h := congrArg (Group.Abelianization.lift χ) hs
    simp only [Group.Abelianization.lift_apply_of] at h
    rw [h, hx]
  · have h := congrArg (Group.Abelianization.lift χ) hs
    simp only [map_inv, Group.Abelianization.lift_apply_of] at h
    rw [h, inv_pow, hx, inv_one]

end AxisCharacter

open AxisCharacter

public section

/-- Algebraic obstruction of Theorem 4.4 for any primitive homology class.
Here primitivity is the existence of an integral functional taking value one. -/
theorem axisWord_necessary_homology (hm : 2 ≤ m) (hp : ∀ i, 0 < p i) (hd : 2 ≤ d)
    (hy : ∃ l : FreeAbelianGroup (Fin m) →+ ℤ, l (Additive.ofMul (Group.Abelianization.of y)) = 1)
    (h : axisWord p ∈ Subgroup.normalClosure {y ^ d}) :
    ∃ i : Fin m, (Group.Abelianization.of y = Group.Abelianization.of (FreeGroup.of i) ∨
      Group.Abelianization.of y = (Group.Abelianization.of (FreeGroup.of i))⁻¹) ∧ d ∣ p i := by
  obtain ⟨l, hl⟩ := hy
  change l (cls y) = 1 at hl
  obtain ⟨t, ht, hs⟩ := exists_axis_perturbation (cls y) l hl
  have hd0 : d ≠ 0 := by omega
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂˣ, IsPrimitiveRoot ζ d :=
    ⟨_, (Complex.isPrimitiveRoot_exp d hd0).isUnit_unit hd0⟩
  let χ := twist l t ζ two
  have hyζ : IsPrimitiveRoot (χ y) d := by
    change IsPrimitiveRoot (ζ ^ l (cls y) * two ^ t (cls y)) d
    simpa [hl, ht] using hζ
  obtain ⟨i, hi⟩ := LineAffine.exists_killed_power (by omega : 1 ≤ m) χ
    (hyζ.ne_one hd) hyζ.pow_eq_one h
  have hti : t (FreeAbelianGroup.of i) = 0 := by
    apply twist_torsion hζ.pow_eq_one (by omega) (hp i) (r := l (cls (FreeGroup.of i)))
    exact hi
  have hsigned : Group.Abelianization.of y = Group.Abelianization.of (FreeGroup.of i) ∨
      Group.Abelianization.of y = (Group.Abelianization.of (FreeGroup.of i))⁻¹ := hs i hti
  exact ⟨i, hsigned, signed_divisibility hyζ hi hsigned⟩

/-- The identical obstruction for an element of a free basis, as required in
Definition 4.2. No condition on a preferred basing enters the conclusion. -/
theorem axisWord_necessary (hm : 2 ≤ m) (hp : ∀ i, 0 < p i) (hd : 2 ≤ d)
    (hy : ∃ a : MulAut (FreeGroup (Fin m)), ∃ i, a (FreeGroup.of i) = y)
    (h : axisWord p ∈ Subgroup.normalClosure {y ^ d}) :
    ∃ i : Fin m, (Group.Abelianization.of y = Group.Abelianization.of (FreeGroup.of i) ∨
      Group.Abelianization.of y = (Group.Abelianization.of (FreeGroup.of i))⁻¹) ∧ d ∣ p i :=
  axisWord_necessary_homology hm hp hd (axis_split_of_primitive hy) h

/-- The powered one-generator quotient in Section 4. This also detects
nontriviality when the selected generator is the last one. -/
theorem axisWord_mem_normalClosure_iff (hm : 2 ≤ m) (hp : ∀ i, 0 < p i) (hd : 2 ≤ d)
    (i : Fin m) :
    axisWord p ∈ Subgroup.normalClosure {FreeGroup.of i ^ d} ↔ d ∣ p i := by
  refine ⟨fun h => ?_, axisWord_mem_normalClosure i⟩
  obtain ⟨j, hs, hj⟩ := axisWord_necessary hm hp hd ⟨1, i, rfl⟩ h
  exact axisBasis_eq_of_signed hs ▸ hj

theorem axisWord_ne_one (hm : 2 ≤ m) (hp : ∀ i, 0 < p i) : axisWord p ≠ 1 := by
  let i : Fin m := ⟨0, by omega⟩
  have hi := hp i
  have hd : 2 ≤ p i + 1 := by omega
  intro h
  have hdiv := (axisWord_mem_normalClosure_iff hm hp hd i).mp (by rw [h]; exact Subgroup.one_mem _)
  exact Nat.not_succ_le_self _ (Nat.le_of_dvd hi hdiv)

end
end Brunnian
