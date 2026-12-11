import SurfaceConcordance.BandCalculus
import SurfaceConcordance.BandTrack
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! An explicit choice of the smooth even cutoff required in (4.1). -/

noncomputable section
namespace SurfaceConcordance.Band

open scoped ContDiff

def cutoff (s : ℝ) : ℝ := Real.smoothTransition ((4 - s ^ 2) / 3)

theorem cutoff_range (s : ℝ) : cutoff s ∈ Set.Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cutoff_even (s : ℝ) : cutoff (-s) = cutoff s := by simp [cutoff]

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff := by unfold cutoff; fun_prop

theorem cutoff_flat (s : ℝ) (h : s ∈ Set.Icc (-1 : ℝ) 1) : cutoff s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  obtain ⟨hl,hr⟩ := h
  nlinarith [mul_nonneg (show 0 ≤ s+1 by linarith) (show 0 ≤ 1-s by linarith)]

theorem cutoff_at_zero : cutoff 0 = 1 := cutoff_flat _ (by constructor <;> norm_num)

theorem cutoff_supported {s : ℝ} (h : 2 ≤ |s|) : cutoff s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [le_abs] at h
  rcases h with h | h
  · nlinarith [sq_nonneg (s - 2)]
  · nlinarith [sq_nonneg (s + 2)]

/-- The conclusion about the unordered local double circle now uses a
specified cutoff and needs no smooth-function or parity premises. -/
def modelUnorderedCircle {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    UnorderedDouble (modelTrack cutoff r ε) ≃ₜ UnitAddCircle :=
  trackUnorderedCircle cutoff_even cutoff_at_zero hr he

/-- Actual transverse tangent-space intersection for the chosen cutoff. -/
theorem model_track_transverse {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) (x : ℝ)
    (w : (ℝ × Plane) × Plane) :
    ∃ d₁ d₂ : ℝ × Plane,
      fderiv ℝ (positiveTrack cutoff r ε) (x, 1 / 2, 0) d₁ +
      fderiv ℝ (negativeTrack cutoff r ε) (x, 1 / 2, 0) d₂ = w :=
  track_transverse_in_coordinates cutoff_flat hr he x w

end SurfaceConcordance.Band
