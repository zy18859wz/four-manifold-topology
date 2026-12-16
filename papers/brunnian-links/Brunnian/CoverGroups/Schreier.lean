module

public import Brunnian.CoverGroups.Power
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# An explicit basis for the cyclic kernel

Choose the letter `i` and send it to the additive generator of `ZMod d`.
Only the final edge of the cycle contributes to the basis. All remaining
letters contribute one generator on each sheet.

We prove freeness with the indicated basis by giving inverse homomorphisms.
The inverse reads a word simultaneously from all possible starting sheets.
Its definition uses the universal property of the free group, so that the
rewriting already respects reductions.
-/

@[expose] public section

namespace Brunnian.CoverGroups

open Multiplicative

variable {α : Type*}

/-- Labels of the lifted components other than the branch component. -/
abbrev SheetLabel (i : α) (d : ℕ) := ZMod d × {k : α // k ≠ i}

/-- A letter `none` for the full cycle, and one letter for each component on each sheet. -/
abbrev SchreierWord (i : α) (d : ℕ) := FreeGroup (Option (SheetLabel i d))

variable [DecidableEq α] (i : α) (d : ℕ)

/-- The character dual to the `i`th free generator. -/
def character : FreeGroup α →* Multiplicative (ZMod d) :=
  FreeGroup.lift fun k => if k = i then ofAdd 1 else 1

@[simp] theorem character_apply_self :
    character i d (FreeGroup.of i) = ofAdd 1 := by simp [character]

@[simp] theorem character_apply_ne {k : α} (h : k ≠ i) :
    character i d (FreeGroup.of k) = 1 := by simp [character, h]

/-- The based meridian on sheet `j`, with basing along the first `j.val` steps of the cycle. -/
def liftedMeridian (t : SheetLabel i d) : (character i d).ker :=
  ⟨FreeGroup.of i ^ t.1.val * FreeGroup.of t.2.val * (FreeGroup.of i ^ t.1.val)⁻¹, by
    simp only [MonoidHom.mem_ker, map_mul, character_apply_ne _ _ t.2.property,
      mul_one, map_inv, mul_inv_cancel]⟩

@[simp] theorem liftedMeridian_val (t : SheetLabel i d) :
    (liftedMeridian i d t : FreeGroup α) =
      FreeGroup.of i ^ t.1.val * FreeGroup.of t.2.val * (FreeGroup.of i ^ t.1.val)⁻¹ := rfl

/-- Evaluation of the proposed basis in the kernel. -/
def decode : SchreierWord i d →* (character i d).ker :=
  FreeGroup.lift fun
    | none => powerLift (character_apply_self i d)
    | some t => liftedMeridian i d t

@[simp] theorem decode_none :
    decode i d (FreeGroup.of none) = powerLift (character_apply_self i d) := by
  simp [decode]

@[simp] theorem decode_some (t : SheetLabel i d) :
    decode i d (FreeGroup.of (some t)) = liftedMeridian i d t := by
  simp [decode]

/- A right action on sheets, decorated with words. Multiplication concatenates
the two outputs, reading the second factor from the sheet reached by the first. -/
@[ext] structure Reading (d : ℕ) (W : Type*) where
  shift : ZMod d
  output : ZMod d → W

namespace Reading

variable {d : ℕ} {W : Type*} [Group W]

instance : One (Reading d W) := ⟨⟨0, fun _ => 1⟩⟩
instance : Mul (Reading d W) :=
  ⟨fun r s => ⟨r.shift + s.shift, fun j => r.output j * s.output (j + r.shift)⟩⟩
instance : Inv (Reading d W) :=
  ⟨fun r => ⟨-r.shift, fun j => (r.output (j - r.shift))⁻¹⟩⟩

@[simp] theorem one_shift : (1 : Reading d W).shift = 0 := rfl
@[simp] theorem one_output (j : ZMod d) : (1 : Reading d W).output j = 1 := rfl
theorem mul_shift (r s : Reading d W) : (r * s).shift = r.shift + s.shift := rfl
theorem mul_output (r s : Reading d W) (j : ZMod d) :
    (r * s).output j = r.output j * s.output (j + r.shift) := rfl
theorem inv_shift (r : Reading d W) : r⁻¹.shift = -r.shift := rfl
theorem inv_output (r : Reading d W) (j : ZMod d) :
    r⁻¹.output j = (r.output (j - r.shift))⁻¹ := rfl

instance : Group (Reading d W) where
  mul_assoc r s t :=
    Reading.ext (by simp [mul_shift, add_assoc])
      (by funext j; simp [mul_output, mul_shift, mul_assoc, add_assoc])
  one_mul r := Reading.ext (by simp [mul_shift]) (by funext j; simp [mul_output])
  mul_one r := Reading.ext (by simp [mul_shift]) (by funext j; simp [mul_output])
  inv_mul_cancel r := Reading.ext (by simp [mul_shift, inv_shift])
    (by funext j; simp [mul_output, inv_output, inv_shift, sub_eq_add_neg])

end Reading

open Reading

def scan : FreeGroup α →* Reading d (SchreierWord i d) :=
  FreeGroup.lift fun k =>
    if h : k = i then
      ⟨1, fun j => if j.val + 1 = d then FreeGroup.of none else 1⟩
    else
      ⟨0, fun j => FreeGroup.of (some (j, ⟨k, h⟩))⟩

theorem scan_self :
    scan i d (FreeGroup.of i) =
      ⟨1, fun j => if j.val + 1 = d then FreeGroup.of none else 1⟩ := by
  simp [scan]

theorem scan_ne {k : α} (h : k ≠ i) :
    scan i d (FreeGroup.of k) = ⟨0, fun j => FreeGroup.of (some (j, ⟨k, h⟩))⟩ := by
  simp [scan, h]

theorem scan_shift (x : FreeGroup α) :
    (scan i d x).shift = (character i d x).toAdd := by
  induction x with
  | one => simp
  | of k =>
    by_cases h : k = i
    · subst k
      rw [scan_self, character_apply_self]
      rfl
    · rw [scan_ne _ _ h, character_apply_ne _ _ h]
      rfl
  | inv_of k ih => rw [map_inv, inv_shift, ih, map_inv, toAdd_inv]
  | mul x y hx hy => rw [map_mul, mul_shift, hx, hy, map_mul, toAdd_mul]

/-- Rewriting at the initial sheet is multiplicative on closed loops. -/
def encode : (character i d).ker →* SchreierWord i d where
  toFun x := (scan i d x.val).output 0
  map_one' := by simp
  map_mul' x y := by
    simp only [Subgroup.coe_mul, map_mul, mul_output, scan_shift,
      MonoidHom.mem_ker.mp x.property, toAdd_one, add_zero]

variable [NeZero d]

theorem cycle_edge {G : Type*} [Group G] (a : G) (j : ZMod d) :
    (if j.val + 1 = d then a ^ d else 1) =
      a ^ j.val * a * (a ^ (j + 1).val)⁻¹ := by
  have hcast : j + 1 = ((j.val + 1 : ℕ) : ZMod d) := by simp
  rw [hcast, ← pow_succ]
  by_cases h : j.val + 1 = d
  · simp [h]
  · have hn : j.val + 1 < d := by have := j.val_lt; omega
    rw [ite_eq_right h, ZMod.val_natCast_of_lt hn, mul_inv_cancel]

/-- The output of a path is its based word, using the chosen trees at both endpoints. -/
theorem decode_scan (x : FreeGroup α) (j : ZMod d) :
    (decode i d ((scan i d x).output j) : FreeGroup α) =
      FreeGroup.of i ^ j.val * x * (FreeGroup.of i ^ (j + (character i d x).toAdd).val)⁻¹ := by
  induction x generalizing j with
  | one => simp
  | of k =>
    by_cases h : k = i
    · subst k
      rw [scan_self, character_apply_self, toAdd_ofAdd, ← cycle_edge d]
      simp only [apply_ite (decode i d), decode_none, map_one]
      split <;> rfl
    · rw [scan_ne _ _ h, character_apply_ne _ _ h, toAdd_one, add_zero]
      exact congrArg Subtype.val (decode_some i d (j, ⟨k, h⟩))
  | inv_of k ih =>
    rw [map_inv, inv_output, map_inv, Subgroup.coe_inv, ih,
        scan_shift, sub_add_cancel, map_inv, toAdd_inv, sub_eq_add_neg]
    group
  | mul x y hx hy =>
    rw [map_mul, mul_output, map_mul, Subgroup.coe_mul, hx, hy, scan_shift,
        map_mul, toAdd_mul, add_assoc]
    group

theorem decode_encode (x : (character i d).ker) :
    decode i d (encode i d x) = x := by
  apply Subtype.ext
  change (decode i d ((scan i d x.val).output 0) : FreeGroup α) = x.val
  rw [decode_scan, MonoidHom.mem_ker.mp x.property]
  simp

theorem scan_cycle (n : ℕ) (hn : n ≤ d) :
    (scan i d (FreeGroup.of i ^ n)).output 0 =
      if n = d then FreeGroup.of none else 1 := by
  induction n with
  | zero => simp [NeZero.ne' d]
  | succ n ih =>
    rw [pow_succ, map_mul, mul_output, ih (by omega), ite_eq_right (by omega),
        one_mul, zero_add, scan_shift, character_pow (character_apply_self i d),
        toAdd_ofAdd, scan_self]
    simp [ZMod.val_natCast_of_lt (show n < d from hn)]

@[simp] theorem encode_cycle :
    encode i d (powerLift (character_apply_self i d)) = FreeGroup.of none := by
  change (scan i d (FreeGroup.of i ^ d)).output 0 = _
  rw [scan_cycle i d d le_rfl, ite_eq_left rfl]

@[simp] theorem encode_meridian (t : SheetLabel i d) :
    encode i d (liftedMeridian i d t) = FreeGroup.of (some t) := by
  rcases t with ⟨j, k, hk⟩
  have hu : (scan i d (FreeGroup.of i ^ j.val)).output 0 = 1 := by
    rw [scan_cycle i d j.val j.val_lt.le, ite_eq_right j.val_lt.ne]
  have hs : (scan i d (FreeGroup.of i ^ j.val)).shift = j := by
    rw [scan_shift, character_pow (character_apply_self i d), toAdd_ofAdd,
        ZMod.natCast_zmod_val]
  change (scan i d (FreeGroup.of i ^ j.val * FreeGroup.of k *
    (FreeGroup.of i ^ j.val)⁻¹)).output 0 = _
  rw [map_mul, mul_output, map_mul, mul_output, mul_shift, map_inv, inv_output,
      hu, hs, scan_ne _ _ hk]
  simp only [zero_add, add_zero, sub_self, hu, inv_one, one_mul, mul_one]

theorem encode_decode : (encode i d).comp (decode i d) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  rintro (_ | t) <;> simp

/-- The actual Schreier basis of the cyclic covering group, prior to branching. -/
def schreierEquiv : SchreierWord i d ≃* (character i d).ker where
  toFun := decode i d
  invFun := encode i d
  left_inv x := DFunLike.congr_fun (encode_decode i d) x
  right_inv := decode_encode i d
  map_mul' := map_mul _

@[simp] theorem schreierEquiv_none : schreierEquiv i d (FreeGroup.of none) =
    powerLift (character_apply_self i d) := decode_none i d

@[simp] theorem schreierEquiv_some (t : SheetLabel i d) :
    schreierEquiv i d (FreeGroup.of (some t)) = liftedMeridian i d t := decode_some i d t

end Brunnian.CoverGroups
