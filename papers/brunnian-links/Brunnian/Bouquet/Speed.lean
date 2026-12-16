module

public import Brunnian.Bouquet.Strips

/-!
# The coordinate on each arc of the axis

Finite ends retain the signed coordinate u = 2t - 1. In the directions
with no wall we expand this coordinate to infinity by dividing by
1 - |u|. The inverse contracts by dividing by 1 + |x - c|.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Topology Function
open scoped unitInterval

variable {n m : ℕ} {i : Fin m} {y u : ℝ} {t : I}

def speed (i : Fin m) (u : ℝ) : ℝ :=
  max 0 (max (if 0 < i.val then 0 else -u) (if i.val + 1 < m then 0 else u))

def extend (i : Fin m) (u : ℝ) : ℝ := center i + u / (1 - speed i u)

def ratio (i : Fin m) (y : ℝ) : ℝ := (y - center i) / (1 + speed i (y - center i))

theorem speed_continuous (i : Fin m) : Continuous (speed i) := by
  unfold speed
  split_ifs <;> fun_prop

theorem speed_nonneg (i : Fin m) (u : ℝ) : 0 ≤ speed i u := le_max_left _ _

theorem speed_le (i : Fin m) (u : ℝ) : speed i u ≤ |u| := by
  unfold speed
  split_ifs <;> exact max_le (abs_nonneg u) (max_le
    (by first | exact abs_nonneg u | exact neg_le_abs u)
    (by first | exact abs_nonneg u | exact le_abs_self u))

theorem speed_div (i : Fin m) (u : ℝ) {s : ℝ} (hs : 0 < s) :
    speed i (u / s) = speed i u / s := by
  simp only [speed,← max_div_div_right hs.le,ite_div,zero_div,neg_div]

theorem speed_left (h : 0 < i.val) (u : ℝ) : speed i u = 0 ∨ speed i u = u := by
  simp only [speed,h,ite_true]
  split_ifs
  · simp
  rw [← max_assoc,max_self]
  exact max_choice _ _

theorem speed_right (h : i.val + 1 < m) (u : ℝ) : speed i u = 0 ∨ speed i u = -u := by
  simp only [speed,h,ite_true]
  split_ifs
  · simp
  rw [max_comm (-u),← max_assoc,max_self]
  exact max_choice _ _

theorem speed_missing_left (h : ¬ 0 < i.val) (u : ℝ) : -u ≤ speed i u := by
  unfold speed
  rw [ite_eq_right h]
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem speed_missing_right (h : ¬ i.val + 1 < m) (u : ℝ) : u ≤ speed i u := by
  unfold speed
  rw [ite_eq_right h]
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem ratio_mem (hy : y ∈ band i) :
    -1 ≤ ratio i y ∧ ratio i y ≤ 1 := by
  have s := speed_nonneg i (y - center i)
  have v : 0 < 1 + speed i (y - center i) := by linarith
  unfold ratio
  rw [le_div_iff₀ v,div_le_iff₀ v]
  constructor
  · by_cases h : 0 < i.val
    · linarith [hy.1 h]
    linarith [speed_missing_left h (y - center i)]
  · by_cases h : i.val + 1 < m
    · linarith [hy.2 h]
    linarith [speed_missing_right h (y - center i)]

theorem ratio_speed (i : Fin m) (y : ℝ) : speed i (ratio i y) < 1 := by
  have v : 0 < 1 + speed i (y - center i) := by linarith [speed_nonneg i (y - center i)]
  rw [ratio,speed_div _ _ v,div_lt_one v]
  linarith

theorem extend_ratio (i : Fin m) (y : ℝ) : extend i (ratio i y) = y := by
  have v : 0 < 1 + speed i (y - center i) := by linarith [speed_nonneg i (y - center i)]
  have h : 1 - speed i (ratio i y) = 1 / (1 + speed i (y - center i)) := by
    rw [ratio,speed_div _ _ v]
    field_simp
    ring
  rw [extend,h,ratio]
  field_simp
  ring

theorem ratio_extend (hu : speed i u < 1) : ratio i (extend i u) = u := by
  have v : 0 < 1 - speed i u := by linarith
  have h : 1 + speed i (u / (1 - speed i u)) = 1 / (1 - speed i u) := by
    rw [speed_div _ _ v]
    field_simp
    ring
  rw [ratio,extend,add_sub_cancel_left,h]
  field_simp

end Brunnian.Bouquet
