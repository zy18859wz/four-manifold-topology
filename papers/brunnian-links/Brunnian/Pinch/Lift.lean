module

public import Brunnian.Pinch.Tube

/-!
# A lift of the collapsed meridian

The first semicircle travels across the strip from its left edge
to its right edge. The other semicircle stays at the wedge point.
The lifted path starts at time zero and ends at time one.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Pinch
open Set Function Filter Topology unitInterval Appendix Bouquet
open scoped OnePoint

open Real

def phase (t : I) : ℝ := 2 * π * t.val

theorem phase_continuous : Continuous phase := by
  unfold phase
  fun_prop

@[simp] theorem phase_zero : phase 0 = 0 := by simp [phase]

@[simp] theorem phase_one : phase 1 = 2 * π := by simp [phase]

theorem turn_ne_zero (x : ℝ) : (cos x,sin x) ≠ (0,0) := by
  intro h
  obtain ⟨hc,hs⟩ := Prod.mk.inj h
  have e := sin_sq_add_cos_sq x
  simp [hc,hs] at e

def across (t : I) := -compress (cos (phase t))

def inward (t : I) := compress (sin (phase t))

theorem transverse_ne (t : I) (h : across t = 0) : inward t ≠ 0 := by
  intro h'
  have hc : cos (phase t) = 0 := compress_eq_zero.mp (neg_eq_zero.mp h)
  have hs : sin (phase t) = 0 := compress_eq_zero.mp h'
  exact turn_ne_zero _ (Prod.ext hc hs)

theorem inward_first {t : I} (h : phase t ≤ π) : 0 ≤ inward t := by
  have h0 : 0 ≤ phase t := mul_nonneg (mul_nonneg zero_le_two pi_pos.le) t.property.1
  simpa [inward] using compress_mono.monotone (sin_nonneg_of_nonneg_of_le_pi h0 h)

theorem inward_second {t : I} (h : π ≤ phase t) : inward t ≤ 0 := by
  have h1 : phase t ≤ 2 * π := mul_le_of_le_one_right
    (mul_nonneg zero_le_two pi_pos.le) t.property.2
  have hs : sin (phase t) ≤ 0 := by
    rw [← sin_sub_two_pi]
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  simpa [inward] using compress_mono.monotone hs

def travel (t : I) : I := if phase t ≤ π then clock (across t) (inward t) else 1

theorem clock_first {t : I} (h : phase t ≤ π) : 0 < max |across t| (inward t) := by
  by_cases hd : across t = 0
  · exact lt_of_lt_of_le (lt_of_le_of_ne (inward_first h) (transverse_ne t hd).symm)
      (le_max_right _ _)
  exact lt_of_lt_of_le (abs_pos.mpr hd) (le_max_left _ _)

theorem clock_half {t : I} (h : phase t = π) : clock (across t) (inward t) = 1 := by
  apply clock_one
  · have h' := compress_mono (neg_lt_zero.mpr (zero_lt_one : (0 : ℝ) < 1))
    simpa [across,h] using h'
  · simp [inward,h]

theorem travel_continuous : Continuous travel := by
  refine continuous_if_le phase_continuous continuous_const ?_ continuousOn_const
    (fun _ h => clock_half h)
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have hf : Continuous (fun s => (across s,inward s)) :=
    (compress_continuous.comp (Real.continuous_cos.comp phase_continuous)).neg.prodMk
      (compress_continuous.comp (Real.continuous_sin.comp phase_continuous))
  exact (clock_continuousAt (clock_first (t := t) ht)).comp
    (f := fun s => (across s,inward s)) (hf.continuousAt (x := t))

@[simp] theorem travel_zero : travel 0 = 0 := by
  rw [travel,phase_zero,ite_eq_left pi_pos.le]
  apply clock_zero
  · have h' := compress_mono (zero_lt_one : (0 : ℝ) < 1)
    simpa [across] using h'
  · simp [inward]

@[simp] theorem travel_one : travel 1 = 1 := by
  rw [travel,phase_one,ite_eq_right (by linarith [pi_pos] : ¬ 2 * π ≤ π)]

theorem travel_turn (t : I) : strip (across t) (inward t) = Wedge.turn (travel t) := by
  rw [travel]
  split
  next h => exact strip_clock (inward_first h)
  next h =>
    have ha := inward_second (le_of_not_ge h)
    rw [Wedge.turn_one]
    by_cases hd : across t = 0
    · exact strip_strict (lt_of_lt_of_le (lt_of_le_of_ne ha (transverse_ne t hd))
        (abs_nonneg _))
    exact strip_out (ha.trans (abs_nonneg _)) hd

end Brunnian.Pinch
