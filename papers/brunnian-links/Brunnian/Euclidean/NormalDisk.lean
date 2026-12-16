module

public import Brunnian.Euclidean.Cylinder
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth compression of the whole complex normal line

The radial coordinate is sent to r / √(1 + r²). Its inverse on
the open unit disk is smooth even at the zero section.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Euclidean.NormalDisk
open Set Topology Function
open scoped ContDiff

def pack (z : ℂ) : ℂ := (Real.sqrt (1 + ‖z‖^2))⁻¹ • z
def unroll (z : ℂ) : ℂ := (Real.sqrt (1 - ‖z‖^2))⁻¹ • z

@[simp] theorem pack_zero : pack 0 = 0 := smul_zero _

theorem smooth : ContDiff ℝ ∞ pack := by
  have p : ContDiff ℝ ∞ (fun z : ℂ => 1 + ‖z‖^2) :=
    contDiff_const.add (contDiff_id.norm_sq ℝ)
  exact ((p.sqrt (by intro z; dsimp; positivity)).inv (by intro z; dsimp; positivity)).smul
    contDiff_id

theorem smooth_inverse : ContDiffOn ℝ ∞ unroll {z : ℂ | ‖z‖^2 < 1} := by
  have p : ContDiff ℝ ∞ (fun z : ℂ => 1 - ‖z‖^2) :=
    contDiff_const.sub (contDiff_id.norm_sq ℝ)
  have h : ∀ z ∈ {z : ℂ | ‖z‖^2 < 1}, 0 < 1 - ‖z‖^2 :=
    fun _ hz => sub_pos.mpr hz
  exact ((p.contDiffOn.sqrt (fun z hz => (h z hz).ne')).inv
    (fun z hz => (Real.sqrt_pos.mpr (h z hz)).ne')).smul contDiffOn_id

theorem pack_norm (z : ℂ) : ‖pack z‖ ^ 2 = ‖z‖^2 / (1 + ‖z‖^2) := by
  rw [pack,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (by positivity),
    div_eq_mul_inv,mul_comm]

theorem pack_lt (z : ℂ) : ‖pack z‖ ^ 2 < 1 := by
  rw [pack_norm,div_lt_iff₀ (by positivity)]
  linarith

theorem inverse_left (z : ℂ) : unroll (pack z) = z := by
  have h : 1 - ‖pack z‖ ^ 2 = (1 + ‖z‖^2)⁻¹ := by
    rw [pack_norm]
    field_simp
    ring
  have v : 0 < Real.sqrt (1 + ‖z‖^2) := by positivity
  rw [unroll,h,Real.sqrt_inv,inv_inv,pack,smul_smul,mul_inv_cancel₀ v.ne',one_smul]

theorem inverse_right {z : ℂ} (hz : ‖z‖^2 < 1) : pack (unroll z) = z := by
  have k := sub_pos.mpr hz
  have h : 1 + ‖unroll z‖ ^ 2 = (1 - ‖z‖^2)⁻¹ := by
    rw [unroll,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt k.le]
    field_simp
    ring
  have v := Real.sqrt_pos.mpr k
  rw [pack,h,Real.sqrt_inv,inv_inv,unroll,smul_smul,mul_inv_cancel₀ v.ne',one_smul]

theorem open_disk : IsOpen {z : ℂ | ‖z‖^2 < 1} :=
  isOpen_lt (continuous_norm.pow 2) continuous_const

theorem emb : IsEmbedding pack := by
  let e : ℂ ≃ₜ {z : ℂ | ‖z‖^2 < 1} :=
    { toFun z := ⟨pack z,pack_lt z⟩
      invFun z := unroll z.val
      left_inv := inverse_left
      right_inv z := Subtype.ext (inverse_right z.property)
      continuous_toFun := smooth.continuous.subtype_mk _
      continuous_invFun := smooth_inverse.continuousOn.domRestrict }
  exact IsEmbedding.subtypeVal.comp e.isEmbedding

end Brunnian.Euclidean.NormalDisk
