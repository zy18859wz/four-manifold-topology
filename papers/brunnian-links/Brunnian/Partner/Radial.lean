module

public import Brunnian.Partner.Glue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Radial coordinates on the cylinder -/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function
open scoped ContDiff

/-- The Euclidean radius in the three-ball factor. -/
def rad (x : V) : ℝ := √(squareSum 2 5 x)

def dilate (r : ℝ) := fiberBall 0 r

variable {x : V} {r : ℝ}

theorem rad_nonneg (x : V) : 0 ≤ rad x := Real.sqrt_nonneg _

theorem rad_sq (x : V) : rad x ^ 2 = squareSum 2 5 x := by
  apply Real.sq_sqrt
  rw [squareSum25]
  positivity

theorem contDiff_squareSum25 : ContDiff ℝ ∞ (squareSum 2 5) := by
  have eq : squareSum 2 5 = fun x => x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := funext squareSum25
  rw [eq]; fun_prop

theorem continuous_rad : Continuous rad := contDiff_squareSum25.continuous.sqrt

theorem dilate_comp (r t : ℝ) : dilate r ∘ dilate t = dilate (r*t) := by
  simp only [dilate, fiberBall_comp, mul_zero, add_zero]

@[simp] theorem dilate_one : dilate 1 = id := fiberBall_zero_one

theorem dilate_inv (hr : r ≠ 0) (x : V) : dilate r (dilate r⁻¹ x) = x := by
  change (dilate r ∘ dilate r⁻¹) x = x
  rw [dilate_comp, mul_inv_cancel₀ hr, dilate_one, id_eq]

theorem inv_dilate (hr : r ≠ 0) (x : V) : dilate r⁻¹ (dilate r x) = x := by
  change (dilate r⁻¹ ∘ dilate r) x = x
  rw [dilate_comp, inv_mul_cancel₀ hr, dilate_one, id_eq]

theorem dilate_cylinder (r : ℝ) : MapsTo (dilate r) cylinder cylinder := by
  intro x hx
  constructor
  · intro i hi
    simp [dilate, fiberBall, show ¬i.val < 2 by omega, hx.1 i hi]
  · rw [squareSum02]; exact (squareSum02 x).symm.trans hx.2

theorem rad_dilate (hr : 0 ≤ r) (x : V) : rad (dilate r x) = r * rad x := by
  apply (sq_eq_sq₀ (rad_nonneg _) (mul_nonneg hr (rad_nonneg _))).mp
  rw [rad_sq, mul_pow, rad_sq, squareSum25, squareSum25]
  norm_num [dilate, fiberBall]
  ring

theorem handle_iff : x ∈ handle ↔ x ∈ cylinder ∧ rad x ≤ 1 := by
  have h : rad x ≤ 1 ↔ squareSum 2 5 x ≤ 1 := by
    rw [← sq_le_sq₀ (rad_nonneg x) zero_le_one, rad_sq, one_pow]
  rw [h]; exact and_assoc.symm

theorem seam_iff : x ∈ seam ↔ x ∈ cylinder ∧ rad x = 1 := by
  have h : rad x = 1 ↔ squareSum 2 5 x = 1 := by
    rw [← sq_eq_sq₀ (rad_nonneg x) zero_le_one, rad_sq, one_pow]
  rw [h]; exact and_assoc.symm

theorem handle_inside_iff (std : HandleFacts) :
    x ∈ int4 handle ↔ x ∈ cylinder ∧ rad x < 1 := by
  constructor
  · intro hx
    obtain ⟨hc, hr⟩ := handle_iff.mp (inside_subset hx)
    exact ⟨hc, lt_of_le_of_ne hr fun h =>
      (std.boundary.ge (seam_iff.mpr ⟨hc, h⟩)).2 hx⟩
  · rintro ⟨hc, hr⟩
    by_contra hn
    have hb : x ∈ bd4 handle := ⟨handle_iff.mpr ⟨hc, hr.le⟩, hn⟩
    exact hr.ne (seam_iff.mp (std.boundary.le hb)).2

theorem ball_iff (hr : 0 < r) :
    x ∈ dilate r '' handle ↔ x ∈ cylinder ∧ rad x ≤ r := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hc, ht⟩ := handle_iff.mp hy
    refine ⟨dilate_cylinder _ hc, ?_⟩
    rw [rad_dilate hr.le]
    exact mul_le_of_le_one_right hr.le ht
  · rintro ⟨hc, ht⟩
    refine ⟨dilate r⁻¹ x, handle_iff.mpr ⟨dilate_cylinder _ hc, ?_⟩, dilate_inv hr.ne' x⟩
    rw [rad_dilate (inv_pos.mpr hr).le, inv_mul_le_iff₀ hr, mul_one]
    exact ht

theorem open_ball_iff (std : HandleFacts) (hr : 0 < r) :
    x ∈ dilate r '' int4 handle ↔ x ∈ cylinder ∧ rad x < r := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hc, ht⟩ := (handle_inside_iff std).mp hy
    refine ⟨dilate_cylinder _ hc, ?_⟩
    rw [rad_dilate hr.le]
    exact mul_lt_of_lt_one_right hr ht
  · rintro ⟨hc, ht⟩
    refine ⟨dilate r⁻¹ x, (handle_inside_iff std).mpr
      ⟨dilate_cylinder _ hc, ?_⟩, dilate_inv hr.ne' x⟩
    rw [rad_dilate (inv_pos.mpr hr).le, inv_mul_lt_iff₀ hr, mul_one]
    exact ht

def band (r : ℝ) : Region := handle \ dilate r '' int4 handle

theorem band_iff (std : HandleFacts) (hr : 0 < r) :
    x ∈ band r ↔ x ∈ cylinder ∧ r ≤ rad x ∧ rad x ≤ 1 := by
  rw [band, mem_sdiff, handle_iff, open_ball_iff std hr]
  exact ⟨fun h => ⟨h.1.1, le_of_not_gt fun p => h.2 ⟨h.1.1, p⟩, h.1.2⟩,
    fun h => ⟨⟨h.1, h.2.2⟩, fun p => (not_lt_of_ge h.2.1) p.2⟩⟩

theorem smooth_rad (std : HandleFacts) (hr : 0 < r) : SmoothOn rad (band r) := by
  let U := {x | 0 < squareSum 2 5 x}
  have hu : IsOpen U := isOpen_lt continuous_const contDiff_squareSum25.continuous
  have hf : ContDiffOn ℝ ∞ rad U :=
    contDiff_squareSum25.contDiffOn.sqrt fun x h => (show 0 < squareSum 2 5 x from h).ne'
  intro x hx
  have hp : 0 < rad x := hr.trans_le ((band_iff std hr).mp hx).2.1
  have h : 0 < squareSum 2 5 x := by rw [← rad_sq]; positivity
  exact ⟨U, hu, h, rad, hf, fun _ _ => rfl⟩

theorem smooth_inv_rad (std : HandleFacts) (hr : 0 < r) :
    SmoothOn (fun x => (rad x)⁻¹) (band r) := by
  let U := {x | 0 < squareSum 2 5 x}
  have hu : IsOpen U := isOpen_lt continuous_const contDiff_squareSum25.continuous
  have hf : ContDiffOn ℝ ∞ rad U :=
    contDiff_squareSum25.contDiffOn.sqrt fun x h => (show 0 < squareSum 2 5 x from h).ne'
  have hg : ContDiffOn ℝ ∞ (fun x => (rad x)⁻¹) U :=
    hf.inv (fun _ h => (Real.sqrt_pos.mpr h).ne')
  intro x hx
  have hp : 0 < rad x := hr.trans_le ((band_iff std hr).mp hx).2.1
  have h : 0 < squareSum 2 5 x := by rw [← rad_sq]; positivity
  exact ⟨U, hu, h, _, hg, fun _ _ => rfl⟩

theorem smooth_dilate {X : Region} {t : V → ℝ} {f : V → V}
    (ht : SmoothOn t X) (hf : SmoothOn f X) :
    SmoothOn (fun x => dilate (t x) (f x)) X := by
  intro x hx
  obtain ⟨U, hu, hxu, g, hg, hge⟩ := ht x hx
  obtain ⟨W, hw, hxw, k, hk, hke⟩ := hf x hx
  refine ⟨U ∩ W, hu.inter hw, ⟨hxu, hxw⟩, fun y => dilate (g y) (k y), ?_, ?_⟩
  · apply contDiffOn_pi.mpr
    intro i
    have hc := (contDiffOn_pi.mp hk i).mono (inter_subset_right (s := U))
    have hd := hg.mono (inter_subset_left (t := W))
    by_cases h : i.val < 2
    · simpa [dilate, fiberBall, h] using hc
    · simpa [dilate, fiberBall, h] using hd.mul hc
  · intro y hy
    change dilate (t y) (f y) = _
    rw [hge ⟨hy.1, hy.2.1⟩, hke ⟨hy.1, hy.2.2⟩]

end Brunnian.Partner

