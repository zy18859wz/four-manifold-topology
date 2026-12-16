module

public import Brunnian.Algebra.Words
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring

/-!
# An affine representation detecting nested commutators

The calculation works over any field. The affine maps need not preserve a
metric. Using arbitrary nonzero slopes lets us perturb a root-of-unity
character by an integral character of infinite order.
-/

@[expose] public section

noncomputable section

namespace Brunnian

open scoped commutatorElement

/-- The affine map `z ↦ slope * z + offset`, with multiplication by composition. -/
@[ext] structure LineAffine (K : Type*) [Field K] where
  slope : Kˣ
  offset : K

namespace LineAffine

variable {K : Type*} [Field K]

instance : Mul (LineAffine K) where
  mul a b := ⟨a.slope * b.slope, a.slope * b.offset + a.offset⟩

instance : One (LineAffine K) where
  one := ⟨1, 0⟩

instance : Inv (LineAffine K) where
  inv a := ⟨a.slope⁻¹, -(↑(a.slope⁻¹) * a.offset)⟩

@[simp] theorem slope_mul (a b : LineAffine K) :
    (a * b).slope = a.slope * b.slope := rfl

@[simp] theorem offset_mul (a b : LineAffine K) :
    (a * b).offset = a.slope * b.offset + a.offset := rfl

@[simp] theorem slope_one : (1 : LineAffine K).slope = 1 := rfl
@[simp] theorem offset_one : (1 : LineAffine K).offset = 0 := rfl

instance : Group (LineAffine K) where
  mul_assoc a b c := LineAffine.ext (mul_assoc _ _ _) (by simp [mul_add, mul_assoc, add_assoc])
  one_mul a := LineAffine.ext (one_mul _) (by simp)
  mul_one a := LineAffine.ext (mul_one _) (by simp)
  inv_mul_cancel a := LineAffine.ext (inv_mul_cancel _) (add_neg_cancel _)

/-- The linear part is multiplicative, even though the offsets are not additive. -/
def slopeHom : LineAffine K →* Kˣ where
  toFun := slope
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Dilation about a fixed point `c`. -/
def center (c : K) : Kˣ →* LineAffine K where
  toFun a := ⟨a, (1 - (a : K)) * c⟩
  map_one' := LineAffine.ext rfl (by simp)
  map_mul' a b := LineAffine.ext rfl (by simp; ring)

@[simp] theorem slope_center (c : K) (a : Kˣ) : (center c a).slope = a := rfl

@[simp] theorem offset_center (c : K) (a : Kˣ) :
    (center c a).offset = (1 - (a : K)) * c := rfl

/-- A nontranslation has a fixed point. Its order is controlled by its slope. -/
theorem pow_eq_one_of_slope {a : LineAffine K} {d : ℕ}
    (ha : a.slope ≠ 1) (hd : a.slope ^ d = 1) : a ^ d = 1 := by
  let c := a.offset / (1 - (a.slope : K))
  have hn : 1 - (a.slope : K) ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt Units.val_eq_one.mp ha))
  have eq : a = center c a.slope := LineAffine.ext rfl (mul_div_cancel₀ _ hn).symm
  calc
    a ^ d = center c a.slope ^ d := congrArg (· ^ d) eq
    _ = 1 := by rw [← map_pow, hd, map_one]

/-- One step of the translation calculation in the proof of Theorem 4.4. -/
theorem commutator_center_zero (a : Kˣ) (b : LineAffine K) :
    ⁅center 0 a, b⁆ = ⟨1, ((a : K) - 1) * b.offset⟩ := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply LineAffine.ext
  · simp [mul_comm]
  · simp; ring

/-- The last input has center `1`, all the others have center `0`. -/
def mark {m : ℕ} (i : Fin m) : K := if i.val + 1 = m then 1 else 0

theorem mark_succ {m : ℕ} (i : Fin m) : mark i.succ = (mark i : K) := by
  simp [mark]

/-- The exact translation term, including its sign. For a singleton the displayed
term is the offset of the last affine transformation. -/
theorem nested_offset {n : ℕ} (a : Fin (n + 1) → Kˣ) :
    (nestedCommutator (fun i => center (mark i) (a i))).offset =
      (1 - (a (Fin.last n) : K)) * ∏ i : Fin n, ((a i.castSucc : K) - 1) := by
  induction n with
  | zero => simp [nestedCommutator, mark]
  | succ n ih =>
    have h0 : mark (0 : Fin (n + 2)) = (0 : K) := by simp [mark]
    rw [nestedCommutator, h0, commutator_center_zero]
    simp only [mark_succ]
    rw [ih (fun i => a i.succ), Fin.prod_univ_succ]
    simp only [Fin.succ_last, Fin.castSucc_succ, Fin.castSucc_zero]
    ring

theorem nested_offset_ne_zero {n : ℕ} (a : Fin (n + 1) → Kˣ) (h : ∀ i, a i ≠ 1) :
    (nestedCommutator (fun i => center (mark i) (a i))).offset ≠ 0 := by
  have hn : ∀ i, (a i : K) ≠ 1 := fun i => mt Units.val_eq_one.mp (h i)
  rw [nested_offset]
  exact mul_ne_zero (sub_ne_zero.mpr (hn _).symm)
    (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hn _))

variable {m d : ℕ} {p : Fin m → ℕ} {y : FreeGroup (Fin m)}

/-- Lift a multiplicative character to the affine action used above. -/
def representation (χ : FreeGroup (Fin m) →* Kˣ) : FreeGroup (Fin m) →* LineAffine K :=
  FreeGroup.lift (fun i => center (mark i) (χ (FreeGroup.of i)))

theorem slope_representation (χ : FreeGroup (Fin m) →* Kˣ) (g : FreeGroup (Fin m)) :
    (representation χ g).slope = χ g := by
  have h : slopeHom.comp (representation χ) = χ := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, representation, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun h g

theorem representation_axisWord (χ : FreeGroup (Fin m) →* Kˣ) :
    representation χ (axisWord p) =
      nestedCommutator (fun i => center (mark i) (χ (FreeGroup.of i) ^ p i)) := by
  rw [map_axisWord]
  apply congrArg nestedCommutator
  funext i
  rw [representation, FreeGroup.lift_apply_of, map_pow]

/-- If the axis dies after imposing `y ^ d = 1`, then every such slope
character kills at least one powered meridian. -/
theorem exists_killed_power (hm : 1 ≤ m) (χ : FreeGroup (Fin m) →* Kˣ)
    (hy : χ y ≠ 1) (hd : χ y ^ d = 1)
    (hw : axisWord p ∈ Subgroup.normalClosure {y ^ d}) :
    ∃ i, χ (FreeGroup.of i) ^ p i = 1 := by
  have hρ : representation χ (y ^ d) = 1 := by
    rw [map_pow]
    apply pow_eq_one_of_slope
    · rwa [slope_representation]
    · rwa [slope_representation]
  have hker : Subgroup.normalClosure {y ^ d} ≤ (representation χ).ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (MonoidHom.mem_ker.mpr hρ))
  have h : representation χ (axisWord p) = 1 := MonoidHom.mem_ker.mp (hker hw)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  by_contra! hne
  apply nested_offset_ne_zero (fun i => χ (FreeGroup.of i) ^ p i) hne
  rw [← representation_axisWord, h, offset_one]

end LineAffine
end Brunnian
