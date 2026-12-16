module

public import Brunnian.Geometry.Ambient
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Smooth height compression relative to a neighborhood of zero

Integrating a smooth cut-off produces a nondecreasing function equal to
the identity near zero, constant past twice the cut-off width. We use a
strictly positive coefficient of the identity at all times. Each height
map is a smooth automorphism of the real line.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function MeasureTheory intervalIntegral
open scoped ContDiff

def weight (ε h : ℝ) : ℝ := 1 - Real.smoothTransition ((h - ε) / ε)

def clip (ε h : ℝ) : ℝ := ∫ x in (0 : ℝ)..h, weight ε x

def blend (ε t : ℝ) : ℝ := t * (1 - ε)

def slide (ε t h : ℝ) : ℝ := (1 - blend ε t) * h + blend ε t * clip ε h

variable {ε t h : ℝ}

theorem weight_smooth (ε : ℝ) : ContDiff ℝ ∞ (weight ε) := by
  apply contDiff_const.sub
  apply Real.smoothTransition.contDiff.comp
  exact (contDiff_id.sub contDiff_const).div_const ε

theorem weight_nonneg (ε h : ℝ) : 0 ≤ weight ε h :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem weight_le (ε h : ℝ) : weight ε h ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

theorem clip_deriv (ε h : ℝ) : HasDerivAt (clip ε) (weight ε h) h := by
  have hc := (weight_smooth ε).continuous
  exact integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _)
    hc.continuousAt

theorem clip_smooth (ε : ℝ) : ContDiff ℝ ∞ (clip ε) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (clip_deriv ε x).differentiableAt, ?_⟩
  rw [show deriv (clip ε) = weight ε from funext fun x => (clip_deriv ε x).deriv]
  exact weight_smooth ε

theorem clip_eq (he : 0 < ε) (hh : h ≤ ε) : clip ε h = h := by
  have eq : EqOn (weight ε) (fun _ => 1) (uIcc 0 h) := by
    intro x hx
    have hx' := hx.2.trans (max_le he.le hh)
    rw [weight, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx') he.le), sub_zero]
  rw [clip, integral_congr eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

theorem clip_nonneg (ε : ℝ) (hh : 0 ≤ h) : 0 ≤ clip ε h :=
  integral_nonneg hh (fun x _ => weight_nonneg ε x)

theorem clip_le (ε : ℝ) (hh : 0 ≤ h) : clip ε h ≤ h := by
  have h' : clip ε h ≤ ∫ _x in (0 : ℝ)..h, (1 : ℝ) := integral_mono_on hh
    ((weight_smooth ε).continuous.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (fun x _ => weight_le ε x)
  simpa using h'

theorem clip_bound (he : 0 < ε) (hh : 0 ≤ h) : clip ε h ≤ 2*ε := by
  rcases le_total h (2*ε) with hle | hge
  · exact (clip_le ε hh).trans hle
  have eq : EqOn (weight ε) (fun _ => 0) (uIcc (2*ε) h) := by
    rw [uIcc_of_le hge]
    intro x hx
    have hx' := hx.1
    rw [weight, Real.smoothTransition.one_of_one_le ((one_le_div he).mpr (by linarith)), sub_self]
  have hc := (weight_smooth ε).continuous
  have hi := integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (2*ε)) (hc.intervalIntegrable (2*ε) h)
  rw [integral_congr eq, intervalIntegral.integral_const, smul_zero, add_zero] at hi
  rw [clip, ← hi]
  exact clip_le ε (show 0 ≤ 2*ε by positivity)

theorem blend_bounds (he : 0 < ε) (hs : ε < 1) (ht : t ∈ Times) :
    0 ≤ blend ε t ∧ blend ε t < 1 := by
  unfold blend
  exact ⟨mul_nonneg ht.1 (sub_nonneg.mpr hs.le),
    lt_of_le_of_lt (mul_le_of_le_one_left (sub_nonneg.mpr hs.le) ht.2) (by linarith)⟩

theorem slide_smooth (ε : ℝ) : ContDiff ℝ ∞ (fun z : ℝ × ℝ => slide ε z.1 z.2) := by
  have hc := clip_smooth ε
  unfold slide blend
  fun_prop

theorem slide_eq (he : 0 < ε) (t : ℝ) (hh : h ≤ ε) : slide ε t h = h := by
  rw [slide, clip_eq he hh]; ring

theorem slide_start (ε h : ℝ) : slide ε 0 h = h := by simp [slide, blend]

theorem slide_between (he : 0 < ε) (hs : ε < 1) (ht : t ∈ Times) (hh : 0 ≤ h) :
    0 ≤ slide ε t h ∧ slide ε t h ≤ h := by
  obtain ⟨h0, h1⟩ := blend_bounds he hs ht
  unfold slide
  refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr h1.le) hh)
    (mul_nonneg h0 (clip_nonneg ε hh)), ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (clip_le ε hh) h0]

theorem slide_end (he : 0 < ε) (hh : h ∈ Times) : slide ε 1 h ≤ 3*ε := by
  rw [slide, blend, one_mul]
  nlinarith [clip_bound he hh.1, clip_nonneg ε hh.1,
    mul_le_of_le_one_right he.le hh.2]

theorem slide_deriv (ε t h : ℝ) :
    HasDerivAt (slide ε t) (1 - blend ε t + blend ε t * weight ε h) h := by
  have h' := ((hasDerivAt_id' h).const_mul (1 - blend ε t)).add
    ((clip_deriv ε h).const_mul (blend ε t))
  rw [mul_one] at h'
  exact h'

theorem slide_inverse (he : 0 < ε) (hs : ε < 1) (ht : t ∈ Times) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ LeftInverse g (slide ε t) := by
  have hc : ContDiff ℝ ∞ (slide ε t) :=
    (slide_smooth ε).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨h0, h1⟩ := blend_bounds he hs ht
  have hp (x : ℝ) : 0 < 1 - blend ε t + blend ε t * weight ε x :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr h1) (mul_nonneg h0 (weight_nonneg ε x))
  have hm : StrictMono (slide ε t) := strictMono_of_deriv_pos fun x =>
    (slide_deriv ε t x).deriv.symm ▸ hp x
  have sur : Surjective (slide ε t) := by
    intro y
    by_cases hy : y ≤ ε
    · exact ⟨y, slide_eq he t hy⟩
    let z := y / (1 - blend ε t)
    have hy' := he.trans (lt_of_not_ge hy)
    have hz : 0 ≤ z := (div_pos hy' (sub_pos.mpr h1)).le
    have hle : y ≤ slide ε t z := by
      rw [slide, show (1 - blend ε t) * z = y from mul_div_cancel₀ y (sub_pos.mpr h1).ne']
      exact le_add_of_nonneg_right (mul_nonneg h0 (clip_nonneg ε hz))
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hz hc.continuous.continuousOn
      (show y ∈ Icc (slide ε t 0) (slide ε t z) from
        ⟨by rw [slide_eq he t he.le]; exact hy'.le, hle⟩)
    exact ⟨x, hx⟩
  let e := (StrictMono.orderIsoOfSurjective _ hm sur).toHomeomorph
  exact ⟨e.symm, e.contDiff_symm_deriv (fun x => (hp x).ne') (slide_deriv ε t) hc,
    e.symm_apply_apply⟩

end Brunnian.Relative

