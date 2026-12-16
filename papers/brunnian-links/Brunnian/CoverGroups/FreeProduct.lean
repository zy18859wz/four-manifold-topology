module

public import Brunnian.CoverGroups.Branch
public import Mathlib.GroupTheory.Coprod.Basic

/-!
# The comparison group in equation (4.1)

Imposing the single power relation on one free generator gives the free
product with a cyclic factor. We identify both maps on the given generators.
-/

@[expose] public section

noncomputable section
namespace Brunnian.CoverGroups

open Multiplicative Subgroup Monoid.Coprod

variable {G : Type*} [Group G] {d : ℕ}

/-- The residue class in the exponent may be represented by any natural lift. -/
theorem pow_sheet {a : G} (ha : a ^ d = 1) (n : ℕ) :
    a ^ (n : ZMod d).val = a ^ n := by
  rw [ZMod.val_natCast]
  calc
    _ = a ^ (n % d + d * (n / d)) := by rw [pow_add, pow_mul, ha, one_pow, mul_one]
    _ = a ^ n := by rw [Nat.mod_add_div]

/-- Universal map from the cyclic group for an element that satisfies the relation. -/
def cyclicEvaluate [NeZero d] {a : G} (ha : a ^ d = 1) :
    Multiplicative (ZMod d) →* G where
  toFun x := a ^ x.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    have he : x.toAdd + y.toAdd = ((x.toAdd.val + y.toAdd.val : ℕ) : ZMod d) := by simp
    rw [toAdd_mul, he, pow_sheet ha, pow_add]

@[simp] theorem cyclicEvaluate_one [NeZero d] {a : G} (ha : a ^ d = 1) :
    cyclicEvaluate ha (ofAdd 1) = a := by
  change a ^ (1 : ZMod d).val = a
  simpa using pow_sheet ha 1

variable {α : Type*} (i : α) (d : ℕ)

/-- One cyclic factor and the free group on all remaining letters. -/
abbrev OneFactor := Multiplicative (ZMod d) ∗ FreeGroup {k // k ≠ i}

variable [DecidableEq α]

def factorMap : FreeGroup α →* OneFactor i d :=
  FreeGroup.lift fun k =>
    if h : k = i then inl (ofAdd 1) else inr (FreeGroup.of ⟨k, h⟩)

@[simp] theorem factorMap_self : factorMap i d (FreeGroup.of i) = inl (ofAdd 1) := by
  simp [factorMap]

@[simp] theorem factorMap_ne {k : α} (h : k ≠ i) :
    factorMap i d (FreeGroup.of k) = inr (FreeGroup.of ⟨k, h⟩) := by
  simp [factorMap, h]

def toFreeProduct : AmbientQuotient i d →* OneFactor i d :=
  QuotientGroup.lift _ (factorMap i d) (by
    apply normalClosure_le_normal
    rintro _ (rfl : _ = FreeGroup.of i ^ d)
    change factorMap i d (FreeGroup.of i ^ d) = 1
    rw [map_pow, factorMap_self, ← map_pow, ← ofAdd_nsmul,
      Nat.smul_one_eq_cast, ZMod.natCast_self, ofAdd_zero, map_one])

@[simp] theorem toFreeProduct_project (w : FreeGroup α) :
    toFreeProduct i d (ambientProjection i d w) = factorMap i d w := rfl

variable [NeZero d]

def fromFreeProduct : OneFactor i d →* AmbientQuotient i d :=
  Monoid.Coprod.lift (cyclicEvaluate (ambientProjection_branch i d))
    (FreeGroup.lift fun k : {k // k ≠ i} => ambientProjection i d (FreeGroup.of k.val))

theorem fromFreeProduct_factorMap :
    (fromFreeProduct i d).comp (factorMap i d) = ambientProjection i d := by
  apply FreeGroup.ext_hom
  intro k
  by_cases h : k = i
  · subst k
    simp [fromFreeProduct]
  · simp [h, fromFreeProduct]

theorem toFreeProduct_fromFreeProduct :
    (toFreeProduct i d).comp (fromFreeProduct i d) = MonoidHom.id _ := by
  apply Monoid.Coprod.hom_ext
  · apply MonoidHom.ext
    intro x
    change toFreeProduct i d (ambientProjection i d (FreeGroup.of i) ^ x.toAdd.val) = inl x
    rw [map_pow, toFreeProduct_project, factorMap_self, ← map_pow, ← ofAdd_nsmul,
        Nat.smul_one_eq_cast, ZMod.natCast_zmod_val]
    rfl
  · apply FreeGroup.ext_hom
    rintro ⟨k, h⟩
    simp [fromFreeProduct, h]

/-- The marked free-product identification (4.1). -/
def oneFactorEquiv : AmbientQuotient i d ≃* OneFactor i d where
  toFun := toFreeProduct i d
  invFun := fromFreeProduct i d
  left_inv x := by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ x
    exact DFunLike.congr_fun (fromFreeProduct_factorMap i d) w
  right_inv y := DFunLike.congr_fun (toFreeProduct_fromFreeProduct i d) y
  map_mul' := map_mul _

@[simp] theorem oneFactorEquiv_project (w : FreeGroup α) :
    oneFactorEquiv i d (ambientProjection i d w) = factorMap i d w := rfl

theorem factorMap_eq_one_iff (w : FreeGroup α) :
    factorMap i d w = 1 ↔ w ∈ normalClosure {FreeGroup.of i ^ d} := by
  rw [← oneFactorEquiv_project, map_eq_one_iff _ (oneFactorEquiv i d).injective]
  exact QuotientGroup.eq_one_iff _

end Brunnian.CoverGroups
