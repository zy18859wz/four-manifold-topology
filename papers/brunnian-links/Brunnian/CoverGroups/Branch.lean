module

public import Brunnian.CoverGroups.Schreier
public import Brunnian.CoverGroups.QuotientBasis
public import Mathlib.Data.Fintype.Prod

/-!
# Filling the branch component

Here the branch relation is imposed *in the cyclic kernel*. Its quotient
maps injectively to the quotient of the ambient free group, allowing the
axis to be tested in a common group for all sheets.
-/

@[expose] public section

noncomputable section
namespace Brunnian.CoverGroups

open Subgroup

variable {α : Type*} [DecidableEq α] (i : α) (d : ℕ)

/-- The kernel after imposing the single relation corresponding to the branch disk. -/
abbrev BranchGroup :=
  (character i d).ker ⧸ normalClosure {powerLift (character_apply_self i d)}

/-- The comparison group in equation (4.1). -/
abbrev AmbientQuotient := FreeGroup α ⧸ normalClosure {FreeGroup.of i ^ d}

def ambientProjection : FreeGroup α →* AmbientQuotient i d :=
  QuotientGroup.mk' (normalClosure {FreeGroup.of i ^ d})

omit [DecidableEq α] in
@[simp] theorem ambientProjection_branch :
    (ambientProjection i d (FreeGroup.of i)) ^ d = 1 := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))

variable [NeZero d]

/-- Explicit meridional basis after branched filling. -/
def branchedEquiv : FreeGroup (SheetLabel i d) ≃* BranchGroup i d :=
  quotientByExtra (schreierEquiv i d) (schreierEquiv_none i d)

@[simp] theorem branchedEquiv_of (t : SheetLabel i d) :
    branchedEquiv i d (FreeGroup.of t) =
      QuotientGroup.mk' _ (liftedMeridian i d t) := by
  simp [branchedEquiv]

/-- There are exactly `d` generators for each component other than the branch component. -/
theorem card_sheetLabel [Fintype α] :
    Fintype.card (SheetLabel i d) = d * (Fintype.card α - 1) := by
  rw [Fintype.card_prod, ZMod.card, Fintype.card_subtype_compl (fun k => k = i),
    Fintype.card_subtype_eq]

theorem card_sheetLabel_fin {m : ℕ} (k : Fin m) :
    Fintype.card (SheetLabel k d) = d * (m - 1) := by
  rw [card_sheetLabel, Fintype.card_fin]

/-- The comparison homomorphism from the free meridian presentation to (4.1). -/
def ambientLift : FreeGroup (SheetLabel i d) →* AmbientQuotient i d :=
  (quotientInclusion (character_apply_self i d)).comp (branchedEquiv i d).toMonoidHom

theorem ambientLift_injective : Function.Injective (ambientLift i d) :=
  (quotientInclusion_injective _).comp (branchedEquiv i d).injective

@[simp] theorem ambientLift_of (t : SheetLabel i d) :
    ambientLift i d (FreeGroup.of t) =
      ambientProjection i d (FreeGroup.of i) ^ t.1.val *
        ambientProjection i d (FreeGroup.of t.2.val) *
        (ambientProjection i d (FreeGroup.of i) ^ t.1.val)⁻¹ := by
  rw [ambientLift, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, branchedEquiv_of,
      quotientInclusion_mk, liftedMeridian_val, map_mul, map_mul, map_inv, map_pow]
  rfl

/-- Lift of a word with trivial monodromy, based by the chosen path to the sheet. -/
def sheetLoop (w : FreeGroup α) (hw : character i d w = 1) (j : ZMod d) :
    (character i d).ker :=
  ⟨FreeGroup.of i ^ j.val * w * (FreeGroup.of i ^ j.val)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hw, mul_one, mul_inv_cancel]⟩

/-- The lifted word after filling, written in the meridians of the covering link. -/
def sheetClass (w : FreeGroup α) (hw : character i d w = 1) (j : ZMod d) :
    FreeGroup (SheetLabel i d) :=
  (branchedEquiv i d).symm (QuotientGroup.mk' _ (sheetLoop i d w hw j))

@[simp] theorem ambientLift_sheetClass (w : FreeGroup α) (hw : character i d w = 1)
    (j : ZMod d) :
    ambientLift i d (sheetClass i d w hw j) =
      ambientProjection i d (FreeGroup.of i) ^ j.val * ambientProjection i d w *
        (ambientProjection i d (FreeGroup.of i) ^ j.val)⁻¹ := by
  rw [ambientLift, sheetClass, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply, quotientInclusion_mk]
  change ambientProjection i d (FreeGroup.of i ^ j.val * w * (FreeGroup.of i ^ j.val)⁻¹) = _
  rw [map_mul, map_mul, map_inv, map_pow]

/-- On each sheet, vanishing is equivalent to the same normal-closure condition downstairs. -/
theorem sheetClass_eq_one_iff (w : FreeGroup α) (hw : character i d w = 1) (j : ZMod d) :
    sheetClass i d w hw j = 1 ↔ w ∈ normalClosure {FreeGroup.of i ^ d} := by
  rw [← (ambientLift_injective i d).eq_iff, map_one, ambientLift_sheetClass,
      mul_inv_eq_one, mul_eq_left]
  exact QuotientGroup.eq_one_iff _

end Brunnian.CoverGroups
