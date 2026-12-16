module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Tactic.Group

/-!
# The power relator in a cyclic cover

For any homomorphism to the cyclic group of order `d` with `χ y = 1` in additive
notation, any choice of sheet or basing gives the same conjugacy class of
`y ^ d` in the kernel. This proves the conjugacy assertion after Definition 4.2,
and the normal-closure comparison in Proposition 4.1. No freeness is needed.
-/

@[expose] public section

namespace Brunnian.CoverGroups

open Multiplicative Subgroup

variable {G : Type*} [Group G] {d : ℕ} {χ : G →* Multiplicative (ZMod d)} {y : G}

/-- The sheets visited by repeated traversal of `y`. -/
theorem character_pow (h : χ y = ofAdd 1) (n : ℕ) : χ (y ^ n) = ofAdd (n : ZMod d) := by
  rw [map_pow, h, ← ofAdd_nsmul, Nat.smul_one_eq_cast]

/-- The closed lift of the `d`-fold traversal of `y`, as an element of the kernel. -/
def powerLift (h : χ y = ofAdd 1) : χ.ker :=
  ⟨y ^ d, by rw [MonoidHom.mem_ker, character_pow h, ZMod.natCast_self]; rfl⟩

@[simp] theorem powerLift_val (h : χ y = ofAdd 1) : (powerLift h : G) = y ^ d := rfl

variable [NeZero d]

theorem surjective_of_generator (h : χ y = ofAdd 1) : Function.Surjective χ := by
  intro z
  exact ⟨y ^ z.toAdd.val, by rw [character_pow h, ZMod.natCast_zmod_val]; rfl⟩

/-- The representatives `1, y, …, y ^ (d - 1)` suffice, with a unique sheet index. -/
theorem coset_representatives (h : χ y = ofAdd 1) (g : G) :
    ∃! j : ZMod d, ∃ u : χ.ker, g = (u : G) * y ^ j.val := by
  refine ⟨(χ g).toAdd, ?_, ?_⟩
  · have hu : g * (y ^ (χ g).toAdd.val)⁻¹ ∈ χ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, character_pow h, ZMod.natCast_zmod_val]
      exact mul_inv_cancel _
    exact ⟨⟨_, hu⟩, (inv_mul_cancel_right _ _).symm⟩
  · rintro j ⟨u, rfl⟩
    rw [map_mul, MonoidHom.mem_ker.mp u.property, one_mul, character_pow h,
        ZMod.natCast_zmod_val]
    rfl

/-- Every ambient conjugate of `y ^ d` is obtained by a conjugator in the kernel. -/
theorem conjugate_power (h : χ y = ofAdd 1) (g : G) :
    ∃ u : χ.ker, (u : G) * y ^ d * (u : G)⁻¹ = g * y ^ d * g⁻¹ := by
  obtain ⟨j, ⟨u, rfl⟩, _⟩ := coset_representatives h g
  exact ⟨u, by group⟩

theorem isConj_powerLift (h : χ y = ofAdd 1) (x : χ.ker) :
    IsConj (powerLift h) x ↔ IsConj (y ^ d) (x : G) := by
  constructor
  · rintro hc
    obtain ⟨u, hu⟩ := isConj_iff.mp hc
    exact isConj_iff.mpr ⟨u, congrArg Subtype.val hu⟩
  · rintro hc
    obtain ⟨g, hg⟩ := isConj_iff.mp hc
    obtain ⟨u, hu⟩ := conjugate_power h g
    exact isConj_iff.mpr ⟨u, Subtype.ext (hu.trans hg)⟩

/-- Equality of the normal closures after viewing both as subgroups of `G`. -/
theorem map_normalClosure_power (h : χ y = ofAdd 1) :
    (normalClosure {powerLift h}).map χ.ker.subtype = normalClosure {y ^ d} := by
  apply le_antisymm
  · simpa only [Set.image_singleton, coe_subtype, powerLift_val] using
      map_normalClosure_le {powerLift h} χ.ker.subtype
  · apply (closure_le _).mpr
    intro x hx
    obtain ⟨z, hz, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain rfl : z = y ^ d := hz
    obtain ⟨g, rfl⟩ := isConj_iff.mp hc
    obtain ⟨u, hu⟩ := conjugate_power h g
    refine ⟨u * powerLift h * u⁻¹, conjugatesOfSet_subset_normalClosure ?_, hu⟩
    exact Group.mem_conjugatesOfSet_iff.mpr ⟨_, rfl, isConj_iff.mpr ⟨u, rfl⟩⟩

theorem comap_normalClosure_power (h : χ y = ofAdd 1) :
    (normalClosure {y ^ d}).comap χ.ker.subtype = normalClosure {powerLift h} := by
  rw [← map_normalClosure_power h, comap_map_eq_self_of_injective χ.ker.subtype_injective]

/-- After adding the power relation in the kernel, inclusion still induces an injection. -/
def quotientInclusion (h : χ y = ofAdd 1) :
    (χ.ker ⧸ normalClosure {powerLift h}) →* (G ⧸ normalClosure {y ^ d}) :=
  QuotientGroup.map _ _ χ.ker.subtype (comap_normalClosure_power h).ge

@[simp] theorem quotientInclusion_mk (h : χ y = ofAdd 1) (x : χ.ker) :
    quotientInclusion h (QuotientGroup.mk' _ x) = QuotientGroup.mk' _ (x : G) := rfl

theorem quotientInclusion_injective (h : χ y = ofAdd 1) :
    Function.Injective (quotientInclusion h) :=
  (QuotientGroup.map_injective_iff _ _ _ _).mpr (comap_normalClosure_power h).le

end Brunnian.CoverGroups
