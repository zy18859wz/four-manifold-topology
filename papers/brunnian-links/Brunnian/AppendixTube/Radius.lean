module

public import Brunnian.AppendixTube.Basic

/-!
# Radial homotopy in each normal plane

Away from zero multiply by a positive factor interpolating between
1 and the greater of 1 and reciprocal radius. This fixes every point
of radius at least 1 throughout the homotopy.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube
open Set Function Topology Appendix unitInterval

def factor (t : I) (z : ℂ) := (1 - t.val) + t.val * max 1 ‖z‖⁻¹

def push (t : I) (z : ℂ) := factor t z • z

theorem factor_ge (t : I) (z : ℂ) : 1 ≤ factor t z := by
  unfold factor
  linarith [mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) ‖z‖⁻¹) t.property.1]

theorem push_ne {z : ℂ} (h : z ≠ 0) (t : I) : push t z ≠ 0 :=
  smul_ne_zero (zero_lt_one.trans_le (factor_ge t z)).ne' h

theorem push_zero (z : ℂ) : push 0 z = z := by simp [push,factor]

theorem push_fixed {z : ℂ} (h : 1 ≤ ‖z‖) (t : I) : push t z = z := by
  rw [push,factor,max_eq_left (inv_le_one_of_one_le₀ h),mul_one,sub_add_cancel,one_smul]

theorem push_one {z : ℂ} (h : z ≠ 0) : 1 ≤ ‖push 1 z‖ := by
  rw [push,norm_smul,Real.norm_of_nonneg (zero_le_one.trans (factor_ge _ _))]
  have q : factor 1 z = max 1 ‖z‖⁻¹ := by simp [factor]
  rw [q]
  exact (inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)).ge.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem push_in {z : ℂ} (h : ‖z‖ ≤ 1) (t : I) : ‖push t z‖ ≤ 1 := by
  by_cases e : z = 0
  · simp [push,e]
  have b := norm_pos_iff.mpr e
  rw [push,norm_smul,Real.norm_of_nonneg (zero_le_one.trans (factor_ge _ _)),factor,
    max_eq_right ((one_le_inv₀ b).mpr h),add_mul,mul_assoc,inv_mul_cancel₀ b.ne',mul_one]
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr t.property.2)]

theorem push_continuousAt {X : Type} [TopologicalSpace X]
    {t : X → I} {z : X → ℂ} {x : X} (ht : ContinuousAt t x)
    (hz : ContinuousAt z x) (n : z x ≠ 0) :
    ContinuousAt (fun p => push (t p) (z p)) x := by
  have c := continuous_subtype_val.continuousAt.comp ht
  exact ((continuousAt_const.sub c).add
    (c.mul (continuousAt_const.max (hz.norm.inv₀ (norm_ne_zero_iff.mpr n))))).smul hz

end Brunnian.AppendixTube
