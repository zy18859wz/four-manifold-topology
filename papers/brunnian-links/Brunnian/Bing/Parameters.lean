module

public import Brunnian.Bing.Frame
public import Brunnian.Units.Unknot
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The radii and two diameters of the Bing pattern -/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function Real KnotUnits KnotUnits.Stereo
open scoped ContDiff

/-- No restriction on the radius or angle beyond the open intervals
in the manuscript. -/
structure Parameters where
  a : ℝ
  α : ℝ
  radius : a ∈ Ioo (0:ℝ) 1
  angle : α ∈ Ioo (0:ℝ) (π/2)

namespace Parameters
variable (P : Parameters)

def θ (i : Fin 2) : ℝ := if i = 0 then 0 else P.α
@[simp] theorem θ₀ : P.θ 0 = 0 := rfl
@[simp] theorem θ₁ : P.θ 1 = P.α := rfl

def r := 4/5 * P.a
def q := √(1-P.r^2)

theorem a_pos : 0 < P.a := P.radius.1
theorem a_lt : P.a < 1 := P.radius.2
theorem a_sq : P.a^2 < 1 := by nlinarith [P.a_pos,P.a_lt]
theorem r_pos : 0 < P.r := mul_pos (by norm_num) P.a_pos
theorem r_lt : P.r < 4/5 := by unfold r; linarith [P.a_lt]
theorem r_sq : P.r^2 < 16/25 := by nlinarith [P.r_pos,P.r_lt]
theorem q_pos : 0 < P.q := Real.sqrt_pos.mpr (by linarith [P.r_sq])
theorem q_sq : P.q^2 = 1 - P.r^2 := Real.sq_sqrt (by linarith [P.r_sq])
theorem q_lt : P.q < 1 := by nlinarith [P.q_sq,P.r_pos]
theorem α_pos : 0 < P.α := P.angle.1
theorem α_lt : P.α < π/2 := P.angle.2
theorem sin_pos : 0 < sin P.α := sin_pos_of_pos_of_lt_pi P.α_pos (by linarith [P.α_lt,pi_pos])
theorem cos_pos : 0 < cos P.α := cos_pos_of_mem_Ioo ⟨by linarith [P.α_pos,pi_pos],P.α_lt⟩
theorem cos_lt : cos P.α < 1 := by nlinarith [P.sin_pos,sin_sq_add_cos_sq P.α]

theorem θ_bounds (i : Fin 2) : 0 ≤ P.θ i ∧ P.θ i < π/2 := by
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl|rfl
  · exact ⟨le_rfl,pi_div_two_pos⟩
  · exact ⟨P.α_pos.le,P.α_lt⟩

theorem distinct {i j : Fin 2} (h : i ≠ j) : sin (P.θ i - P.θ j) ≠ 0 := by
  have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
  rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simpa using P.sin_pos.ne'

theorem meet {i j : Fin 2} (h : i ≠ j) {x : V}
    (hi : across (P.θ i) x = 0) (hj : across (P.θ j) x = 0) :
    along (P.θ i) x = 0 := by
  have e : along (P.θ i) x * sin (P.θ i - P.θ j) = 0 := by
    rw [sin_sub]
    calc
      _ = cos (P.θ j) * x 1 - sin (P.θ j) * x 0 := by
        rw [mul_sub,← mul_assoc,← mul_assoc,← y_of_flat hi,← x_of_flat hi]
        ring
      _ = _ := hj
  exact (mul_eq_zero.mp e).resolve_right (P.distinct h)

end Parameters

theorem sign_cancel {s : ℝ} (h : s^2 = 1) (x : ℝ) : s * (s*x) = x := by
  rw [← mul_assoc,← sq,h,one_mul]

theorem norm_sign {s : ℝ} (h : s^2 = 1) : |s| = 1 := by
  rw [← Real.sqrt_sq_eq_abs,h,Real.sqrt_one]

theorem positive_sign {s : ℝ} (h : s^2 = 1) (hp : 0 < s) : s = 1 :=
  (abs_of_pos hp).symm.trans (norm_sign h)

theorem along_h (θ : ℝ) (x : V) :
    along θ (Round.h x) = √(1-9/25 * Round.v x) * along θ x := by
  change cos θ * (√(1-9/25 * Round.v x) * x 0) +
    sin θ * (√(1-9/25 * Round.v x) * x 1) = _
  unfold along
  ring

theorem across_h (θ : ℝ) (x : V) :
    across θ (Round.h x) = √(1-9/25 * Round.v x) * across θ x := by
  change cos θ * (√(1-9/25 * Round.v x) * x 1) -
    sin θ * (√(1-9/25 * Round.v x) * x 0) = _
  unfold across
  ring

theorem along_k (θ : ℝ) (x : V) : along θ (Round.k x) = 4/5 * along θ x := by
  change cos θ * (4/5 * x 0) + sin θ * (4/5 * x 1) = _
  unfold along
  ring

theorem across_k (θ : ℝ) (x : V) : across θ (Round.k x) = 4/5 * across θ x := by
  change cos θ * (4/5 * x 1) - sin θ * (4/5 * x 0) = _
  unfold across
  ring

theorem shadow_cap {x : V} (hx : x ∈ cap) : shadow x ∈ belt := by
  refine ⟨⟨pt_plane _ _ _ _ _,?_,?_⟩,rfl,rfl⟩
  · rw [squareSum02]
    norm_num [shadow,pt]
  · rw [squareSum25]
    exact (squareSum25 x).symm.trans hx.2.2

theorem scale_h {x : V} (hx : x ∈ handle) : 4/5 ≤ √(1-9/25 * Round.v x) := by
  have t : Round.v x ≤ 1 := hx.2.2
  nlinarith [Real.sq_sqrt (Round.h_rad hx).le,Real.sqrt_nonneg (1-9/25 * Round.v x)]

theorem k_ray_eq (P : Parameters) {s : ℝ} (hs : s^2 = 1) (θ : ℝ) (x : V) :
    Round.k (ray θ (s * P.a) x) =
      pt (s * P.r * cos θ) (s * P.r * sin θ) (P.q * x 2) (P.q * x 3) (P.q * x 4) := by
  have e : 1 - 16/25 * Round.u (ray θ (s * P.a) x) = 1 - P.r^2 := by
    rw [u_ray,mul_pow,hs,Parameters.r]
    ring
  rw [Round.k,e]
  funext j
  simp only [Round.scale,ray,pt,Parameters.q,Parameters.r]
  split_ifs <;> first | omega | ring

end Brunnian.Bing
