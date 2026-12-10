import Mathlib.Topology.ContinuousMap.Algebra
import EmbeddedSurfaces.Geometry.SeedCutBallBanks
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! A supported swap for the middle two disk faces of each handle pair.
In a normalized planar chart the centers are −1 and +1. Counter-rotation
on each disk makes the final map preserve the entire disk parameter. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Topology
namespace EmbeddedSurfaces.Geometry.Seed.FaceSwap

private def spin (c : ℂ) (a : C(ℝ,ℝ)) (z : ℂ) : ℂ :=
  c + (Circle.exp (a ‖z-c‖) : ℂ)*(z-c)

private theorem radius (c : ℂ) (a : C(ℝ,ℝ)) (z : ℂ) :
    ‖spin c a z - c‖ = ‖z-c‖ := by simp [spin,norm_mul]

private theorem inverse_spin (c : ℂ) (a : C(ℝ,ℝ)) (z : ℂ) : spin c (-a) (spin c a z) = z := by
  rw [spin,radius]
  simp only [ContinuousMap.neg_apply,Circle.exp_neg,Circle.coe_inv,spin,add_sub_cancel_left]
  rw [←mul_assoc,inv_mul_cancel₀ (Circle.coe_ne_zero _),one_mul]
  abel

private theorem spin_cont (c : ℂ) (a : C(ℝ,ℝ)) : Continuous (spin c a) := by
  unfold spin
  have h := continuous_subtype_val.comp (Circle.exp.continuous.comp (a.continuous.comp
    (continuous_norm.comp (continuous_id.sub (continuous_const (y := c))))))
  exact continuous_const.add (h.mul (continuous_id.sub continuous_const))

private def motion (c : ℂ) (a : C(ℝ,ℝ)) : ℂ ≃ₜ ℂ where
  toFun := spin c a
  invFun := spin c (-a)
  left_inv := inverse_spin c a
  right_inv z := by simpa using inverse_spin c (-a) z
  continuous_toFun := spin_cont c a
  continuous_invFun := spin_cont c (-a)

private def angle (r R : ℝ) : C(ℝ,ℝ) :=
  ⟨fun t => Real.pi * min 1 (max 0 ((R-t)/(R-r))),by fun_prop⟩

private theorem full_turn (c : ℂ) {r R : ℝ} (hr : r<R) {z : ℂ} (h : ‖z-c‖ ≤ r) :
    motion c (angle r R) z = c-(z-c) := by
  have hx : 1 ≤ (R-‖z-c‖)/(R-r) := by apply (le_div_iff₀ (sub_pos.mpr hr)).mpr; linarith
  have eqn : angle r R ‖z-c‖ = Real.pi := by
    change Real.pi * min 1 (max 0 _) = _
    rw [min_eq_left (hx.trans (le_max_right ..)),mul_one]
  change c+(Circle.exp (angle r R ‖z-c‖):ℂ)*(z-c) = _
  rw [eqn,Circle.coe_exp,Complex.exp_pi_mul_I]
  ring

private theorem fixed (c : ℂ) {r R : ℝ} (hr : r<R) {z : ℂ} (h : R ≤ ‖z-c‖) :
    motion c (angle r R) z = z := by
  have hn : (R-‖z-c‖)/(R-r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hr.le)
  simp [motion,spin,angle,max_eq_left hn]

def swap : ℂ ≃ₜ ℂ :=
  ((motion 0 (angle (5/4) 2)).trans (motion (-1) (angle (1/4) (1/2)))).trans
      (motion 1 (angle (1/4) (1/2)))

private theorem swap_apply (z : ℂ) :
    swap z = motion 1 (angle (1/4) (1/2)) (motion (-1) (angle (1/4) (1/2)) (motion 0 (angle (5/4) 2) z)) := rfl

private theorem gap (z c : ℂ) : ‖z‖ ≤ ‖z-c‖+‖c‖ := by simpa using norm_add_le (z-c) c

/-- The swap fixes the complement of its radius-two support pointwise. -/
theorem swap_fixed {z : ℂ} (h : 2 ≤ ‖z‖) : swap z = z := by
  have A := gap z (-1); have B := gap z 1
  simp only [norm_neg,norm_one] at A B
  rw [swap_apply]
  rw [fixed 0 (z := z) (by norm_num : (5/4:ℝ)<2) (by simpa using h),
    fixed (-1) (z := z) (by norm_num : (1/4:ℝ)<1/2) (by linarith),
    fixed 1 (z := z) (by norm_num : (1/4:ℝ)<1/2) (by linarith)]

private theorem near {c u : ℂ} (hc : ‖c‖=1) (hu : ‖u‖≤1/4) : ‖c+u‖ ≤ 5/4 := by
  linarith [norm_add_le c u]

theorem left_disk (u : ℂ) (hu : ‖u‖≤1/4) : swap (-1+u) = 1+u := by
  have H := near (c := (-1:ℂ)) (by simp) hu
  have G := gap (2:ℂ) u
  norm_num at G
  rw [swap_apply]
  rw [full_turn 0 (z := -1+u) (by norm_num : (5/4:ℝ)<2) (by simpa using H)]
  rw [show (0:ℂ)-(-1+u-0) = 1-u by ring]
  rw [fixed (-1) (z := 1-u) (by norm_num : (1/4:ℝ)<1/2) (by
    rw [show (1-u)-(-1) = 2-u by ring]; linarith)]
  rw [full_turn 1 (z := 1-u) (by norm_num : (1/4:ℝ)<1/2) (by simpa using hu)]
  ring

theorem right_disk (u : ℂ) (hu : ‖u‖≤1/4) : swap (1+u) = -1+u := by
  have H := near (c := (1:ℂ)) (by simp) hu
  have G := gap (2:ℂ) u
  norm_num at G
  rw [swap_apply]
  rw [full_turn 0 (z := 1+u) (by norm_num : (5/4:ℝ)<2) (by simpa using H)]
  rw [show (0:ℂ)-(1+u-0) = -1-u by ring]
  rw [full_turn (-1) (z := -1-u) (by norm_num : (1/4:ℝ)<1/2)
    (by rw [show (-1-u)-(-1) = -u by ring,norm_neg]; exact hu)]
  rw [show (-1:ℂ)-(-1-u-(-1)) = -1+u by ring]
  apply fixed 1 (by norm_num : (1/4:ℝ)<1/2)
  rw [show (-1+u)-1 = -(2-u) by ring,norm_neg]
  linarith

end EmbeddedSurfaces.Geometry.Seed.FaceSwap
