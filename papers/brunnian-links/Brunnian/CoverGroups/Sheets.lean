module

public import Brunnian.CoverGroups.FreeProduct
public import Brunnian.Algebra.Axis

/-!
# Axis words in a branched covering link

Proposition 4.1, group-theoretic part. We test every lifted axis in the
filled kernel, compute the words for two components with both choices of
branch component, and then delete all but the specified lift.
-/

@[expose] public section

noncomputable section
namespace Brunnian.CoverGroups

open scoped commutatorElement
open Multiplicative

variable {G : Type*} [Group G] {m d : ℕ} [NeZero d]

/-- Divisibility in the free-product coordinates of equation (4.1). -/
theorem axisWord_factorMap_eq_one_iff (hm : 2 ≤ m) {p : Fin m → ℕ} (hp : ∀ k, 0 < p k)
    (hd : 2 ≤ d) (i : Fin m) :
    factorMap i d (axisWord p) = 1 ↔ d ∣ p i :=
  (factorMap_eq_one_iff i d _).trans (axisWord_mem_normalClosure_iff hm hp hd i)

/-- The shift in the sheet index is taken modulo `d`, even for large `p`. -/
theorem conjugate_commutator {a : G} (ha : a ^ d = 1) (b : G)
    (j : ZMod d) (p q : ℕ) :
    a ^ j.val * ⁅a ^ p, b ^ q⁆ * (a ^ j.val)⁻¹ =
      (a ^ (j + p).val * b * (a ^ (j + p).val)⁻¹) ^ q *
        ((a ^ j.val * b * (a ^ j.val)⁻¹) ^ q)⁻¹ := by
  have hj : j + p = ((j.val + p : ℕ) : ZMod d) := by simp
  rw [hj, pow_sheet ha, pow_add, conj_pow, conj_pow]
  group

/-- The lift of `[a ^ p, b ^ q]` is `b_(j+p) ^ q · b_j ^ (-q)`. -/
def pairWord (i : Fin m) (k : {k // k ≠ i}) (j : ZMod d) (p q : ℕ) :
    FreeGroup (SheetLabel i d) :=
  FreeGroup.of (j + p, k) ^ q * (FreeGroup.of (j, k) ^ q)⁻¹

theorem ambientLift_pairWord (i : Fin m) (k : {k // k ≠ i}) (j : ZMod d) (p q : ℕ) :
    ambientLift i d (pairWord i k j p q) =
      ambientProjection i d (FreeGroup.of i) ^ j.val *
        ambientProjection i d ⁅FreeGroup.of i ^ p, FreeGroup.of k.val ^ q⁆ *
        (ambientProjection i d (FreeGroup.of i) ^ j.val)⁻¹ := by
  simp only [pairWord, map_mul, map_pow, map_inv, ambientLift_of, map_commutatorElement]
  exact (conjugate_commutator (ambientProjection_branch i d)
    (ambientProjection i d (FreeGroup.of k.val)) j p q).symm

/-- Class of the lift of the paper's nested word, in the marked free group. -/
def axisClass (hm : 2 ≤ m) (p : Fin m → ℕ) (i : Fin m) (j : ZMod d) :
    FreeGroup (SheetLabel i d) :=
  sheetClass i d (axisWord p) (axisWord_map_comm hm _) j

/-- The divisibility test holds on *each* sheet after imposing the branch relation. -/
theorem axisClass_eq_one_iff (hm : 2 ≤ m) {p : Fin m → ℕ} (hp : ∀ k, 0 < p k)
    (hd : 2 ≤ d) (i : Fin m) (j : ZMod d) :
    axisClass hm p i j = 1 ↔ d ∣ p i :=
  (sheetClass_eq_one_iff i d (axisWord p) (axisWord_map_comm hm _) j).trans
    (axisWord_mem_normalClosure_iff hm hp hd i)

/-- Equation (4.2) with the sign determined by the original order of the two letters. -/
theorem axisClass_two (p : Fin 2 → ℕ) (i : Fin 2) (k : {k // k ≠ i}) (j : ZMod d) :
    axisClass le_rfl p i j =
      if i = 0 then pairWord i k j (p i) (p k.val)
      else (pairWord i k j (p i) (p k.val))⁻¹ := by
  apply ambientLift_injective i d
  rw [axisClass, ambientLift_sheetClass]
  have hk := k.property
  by_cases hi : i = 0
  · have h₁ : k.val = 1 := by omega
    have he : axisWord p = ⁅FreeGroup.of i ^ p i, FreeGroup.of k.val ^ p k.val⁆ := by
      rw [h₁, hi, axisWord_two]
    rw [ite_eq_left hi, ambientLift_pairWord, he]
  · have h₁ : i = 1 := by omega
    have h₀ : k.val = 0 := by omega
    have he : axisWord p = ⁅FreeGroup.of i ^ p i, FreeGroup.of k.val ^ p k.val⁆⁻¹ := by
      rw [h₀, h₁, axisWord_two, commutatorElement_inv]
    rw [ite_eq_right hi, map_inv, ambientLift_pairWord, conj_inv, he, map_inv]

omit [NeZero d] in
theorem shifted_label_ne {i : Fin m} (k : {k // k ≠ i}) (j : ZMod d)
    {p : ℕ} (h : ¬d ∣ p) : (j + p, k) ≠ (j, k) := by
  intro he
  have he' : j + p = j := congrArg Prod.fst he
  exact h ((ZMod.natCast_eq_zero_iff p d).mp (add_eq_left.mp he'))

/-- Any deletion map that kills the other meridians sends the lifted axis to
the indicated power, without a choice of coordinates on the target. -/
theorem singleton_axisClass (p : Fin 2 → ℕ) (i : Fin 2) (k : {k // k ≠ i})
    (j : ZMod d) (h : ¬d ∣ p i) (φ : FreeGroup (SheetLabel i d) →* G)
    (hkill : ∀ t : SheetLabel i d, t ≠ (j, k) → φ (FreeGroup.of t) = 1) :
    φ (axisClass le_rfl p i j) =
      if i = 0 then (φ (FreeGroup.of (j, k)) ^ p k.val)⁻¹
      else φ (FreeGroup.of (j, k)) ^ p k.val := by
  rw [axisClass_two p i k]
  have hs := hkill _ (shifted_label_ne k j h)
  split <;> simp only [pairWord, map_mul, map_pow, map_inv, hs, one_pow, one_mul, inv_inv]

/-- Nontriviality after deletion for every retained component, for either sign. -/
theorem singleton_axisClass_ne_one {p : Fin 2 → ℕ} (hp : ∀ k, 0 < p k)
    (i : Fin 2) (k : {k // k ≠ i}) (j : ZMod d) (h : ¬d ∣ p i)
    (φ : FreeGroup (SheetLabel i d) →* G)
    (hkill : ∀ t : SheetLabel i d, t ≠ (j, k) → φ (FreeGroup.of t) = 1)
    (hkeep : ∀ n : ℕ, 0 < n → φ (FreeGroup.of (j, k)) ^ n ≠ 1) :
    φ (axisClass le_rfl p i j) ≠ 1 := by
  rw [singleton_axisClass p i k j h φ hkill]
  split
  · exact mt inv_eq_one.mp (hkeep _ (hp k.val))
  · exact hkeep _ (hp k.val)

/-- Deletion in integer coordinates, with the positive meridian representing one. -/
def keep (i : Fin m) (t : SheetLabel i d) : FreeGroup (SheetLabel i d) →* Multiplicative ℤ :=
  FreeGroup.lift fun t' => if t' = t then ofAdd 1 else 1

theorem keep_axisClass (p : Fin 2 → ℕ) (i : Fin 2) (k : {k // k ≠ i}) (j : ZMod d)
    (h : ¬d ∣ p i) :
    (keep i (j, k) (axisClass le_rfl p i j)).toAdd =
      if i = 0 then -(p k.val : ℤ) else (p k.val : ℤ) := by
  rw [singleton_axisClass p i k j h _ (fun t ht => by simp [keep, ht])]
  split <;> simp [keep, toAdd_pow]

end Brunnian.CoverGroups
