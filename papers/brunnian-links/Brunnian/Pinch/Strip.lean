module

public import Brunnian.Pinch.Model

/-!
# Collapse a tapering strip to a circle

Use signed horizontal displacement d and inward radial distance a.
The open strip |d| < a maps to a single turn. Both edges and the
exterior map to 1. Its tip is the only point excluded from continuity.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Pinch
open Set Function Filter Topology unitInterval Appendix Bouquet
open scoped OnePoint

variable {d a : ℝ}

def clock (d a : ℝ) : I := projIcc 0 1 zero_le_one ((1 + d / max |d| a) / 2)

theorem clock_zero (hd : d < 0) (h : a ≤ |d|) : clock d a = 0 := by
  rw [clock,max_eq_left h,abs_of_neg hd,div_neg,div_self hd.ne]
  norm_num

theorem clock_one (hd : 0 < d) (h : a ≤ |d|) : clock d a = 1 := by
  rw [clock,max_eq_left h,abs_of_pos hd,div_self hd.ne']
  norm_num

theorem clock_continuousAt (h : 0 < max |d| a) :
    ContinuousAt (fun p : ℝ × ℝ => clock p.1 p.2) (d,a) := by
  have hd : Continuous (fun p : ℝ × ℝ => max |p.1| p.2) := by fun_prop
  exact continuous_projIcc.continuousAt.comp
    ((continuousAt_const.add (continuousAt_fst.div hd.continuousAt h.ne')).div_const 2)

def strip (d a : ℝ) : Circle := if 0 ≤ a then Wedge.turn (clock d a) else 1

theorem strip_clock (h : 0 ≤ a) : strip d a = Wedge.turn (clock d a) := ite_eq_left h

theorem strip_out (h : a ≤ |d|) (hd : d ≠ 0) : strip d a = 1 := by
  by_cases ha : 0 ≤ a
  · rw [strip_clock ha]
    rcases hd.lt_or_gt with hn|hp
    · rw [clock_zero hn h,Wedge.turn_zero]
    · rw [clock_one hp h,Wedge.turn_one]
  exact ite_eq_right ha

theorem strip_strict (h : a < |d|) : strip d a = 1 := by
  by_cases hd : d = 0
  · rw [hd,abs_zero] at h
    exact ite_eq_right h.not_ge
  exact strip_out h.le hd

theorem strip_continuousAt (h : d = 0 → a ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => strip p.1 p.2) (d,a) := by
  by_cases ha : 0 < a
  · have hc := clock_continuousAt (ha.trans_le (le_max_right |d| a))
    apply (Wedge.turn.continuous.continuousAt.comp hc).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds ha)] with p hp
    exact strip_clock hp.le
  have hlt : a < |d| := by
    by_cases hd : d = 0
    · rw [hd,abs_zero]
      exact lt_of_le_of_ne (le_of_not_gt ha) (h hd)
    exact lt_of_le_of_lt (le_of_not_gt ha) (abs_pos.mpr hd)
  apply (continuousAt_const (y := (1 : Circle))).congr_of_eventuallyEq
  have hc : Continuous (fun p : ℝ × ℝ => |p.1|) := by fun_prop
  filter_upwards [continuousAt_snd.eventually_lt hc.continuousAt hlt] with p hp
  exact strip_strict hp

theorem center_unique {m : ℕ} {x : ℝ} {i j : Fin m}
    (hi : |x - center i| < 1) (hj : |x - center j| < 1) : i = j := by
  obtain ⟨a,b⟩ := abs_lt.mp hi
  obtain ⟨c,d⟩ := abs_lt.mp hj
  rcases lt_trichotomy i j with k|k|k
  · linarith [center_mono k]
  · exact k
  · linarith [center_mono k]

end Brunnian.Pinch
