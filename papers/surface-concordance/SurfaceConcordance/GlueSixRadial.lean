import SurfaceConcordance.GlueSixDisks
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! An open ball compression fixing the entire closed unit disk.
It allows finite systems of locally flat disk extensions to be shrunk
without changing the attaching maps, even at the rims. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open Metric
namespace Radial
variable {r : ℝ} (hr : 0 < r)

def squeeze (r : ℝ) (x : Euc 4) := ((r+1)/(r+max 1 ‖x‖)) • x
def stretch (r : ℝ) (y : Euc 4) := (r/(r+1-max 1 ‖y‖)) • y

include hr
theorem fixes (x : Euc 4) (h : ‖x‖ ≤ 1) : squeeze r x = x := by
  rw [squeeze,max_eq_left h,div_self (by positivity),one_smul]

theorem small (x : Euc 4) : squeeze r x ∈ ball 0 (r+1) := by
  rw [mem_ball,dist_zero_right,squeeze,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_of_le hr (le_max_right _ _)) (by positivity)

theorem left (x : Euc 4) : stretch r (squeeze r x) = x := by
  rcases le_total ‖x‖ 1 with h|h
  · rw [fixes hr x h,stretch,max_eq_left h,add_sub_cancel_right,
      div_self hr.ne',one_smul]
  have d : 0 < r+‖x‖ := by positivity
  have q : 1 ≤ (r+1)/(r+‖x‖) * ‖x‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ d]
    nlinarith
  rw [stretch,squeeze,max_eq_right h,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    max_eq_right q,smul_smul]
  have t : r+1-(r+1)/(r+‖x‖)*‖x‖ = (r+1)*r/(r+‖x‖) := by field_simp; ring
  rw [t]
  convert one_smul ℝ x using 2
  field_simp

theorem right (y : Euc 4) (hy : y ∈ ball 0 (r+1)) : squeeze r (stretch r y) = y := by
  rw [mem_ball,dist_zero_right] at hy
  rcases le_total ‖y‖ 1 with h|h
  · rw [stretch,max_eq_left h,add_sub_cancel_right,div_self hr.ne',one_smul,fixes hr y h]
  have d : 0 < r+1-‖y‖ := sub_pos.mpr hy
  have q : 1 ≤ r/(r+1-‖y‖) * ‖y‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ d]
    nlinarith
  rw [squeeze,stretch,max_eq_right h,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    max_eq_right q,smul_smul]
  have t : r+r/(r+1-‖y‖)*‖y‖ = (r+1)*r/(r+1-‖y‖) := by field_simp; ring
  rw [t]
  convert one_smul ℝ y using 2
  field_simp

def equiv : Euc 4 ≃ₜ ball (0 : Euc 4) (r+1) where
  toFun x := ⟨squeeze r x,small hr x⟩
  invFun y := stretch r y.val
  left_inv := left hr
  right_inv y := Subtype.ext (right hr y.val y.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    have d (x : Euc 4) : r+max 1 ‖x‖ ≠ 0 := by positivity
    exact (continuous_const.div (continuous_const.add (continuous_const.max continuous_norm)) d).smul continuous_id
  continuous_invFun := by
    have d (y : ball (0 : Euc 4) (r+1)) : r+1-max 1 ‖y.val‖ ≠ 0 := by
      apply sub_ne_zero.mpr
      exact (max_lt (by linarith) (by simpa only [mem_ball,dist_zero_right] using y.property)).ne'
    exact (continuous_const.div (continuous_const.sub
      (continuous_const.max continuous_subtype_val.norm)) d).smul continuous_subtype_val

theorem embedding : IsOpenEmbedding (squeeze r) :=
  isOpen_ball.isOpenEmbedding_subtypeVal.comp (equiv hr).isOpenEmbedding
end Radial

theorem shrink {X : Type*} [TopologicalSpace X] (c : Euc 4 → X) (ec : IsOpenEmbedding c)
    (U : Set X) (op : IsOpen U) (h : ∀ x : Disk, c x.val ∈ U) :
    ∃ d : Euc 4 → X,IsOpenEmbedding d ∧ (∀ x : Disk,d x.val = c x.val) ∧
      range d ⊆ U ∧ range d ⊆ range c := by
  obtain ⟨r,hr,sub⟩ := (isCompact_closedBall (0 : Euc 4) 1).exists_thickening_subset_open
    (op.preimage ec.continuous) (fun x hx => h ⟨x,hx⟩)
  rw [thickening_closedBall hr zero_le_one] at sub
  refine ⟨c ∘ Radial.squeeze r,ec.comp (Radial.embedding hr),?_,?_,?_⟩
  · intro x
    exact congrArg c (Radial.fixes hr x.val (by
      simpa only [mem_closedBall,dist_zero_right] using x.property))
  · rintro _ ⟨x,rfl⟩
    exact sub (Radial.small hr x)
  · exact range_comp_subset_range _ _

end SurfaceConcordance.Sum.Glue.Six
