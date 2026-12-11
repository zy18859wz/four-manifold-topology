import SurfaceConcordance.SevenAnn

/-! Coordinates for the genus-one annulus. On either leg the transverse
parameter is recovered by taking the smaller of two affine coordinates.
This also distinguishes points on different legs, including the corner. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def bendX (t : I) (w : Width) : ℝ :=
  w.val + (3/16 - w.val) * (2 * max (t.val - 1/2) 0)
def bendY (t : I) (w : Width) : ℝ :=
  1 - min t.val (1/2) * (1 - 2 * w.val)

theorem bendX_pos (w : Width) : 0 < 3/16 - w.val := by linarith [w.property.2]
theorem bendY_pos (w : Width) : 0 < 1 - 2 * w.val := by linarith [w.property.2]

theorem bendX_lower (t : I) (w : Width) : w.val ≤ bendX t w := by
  exact le_add_of_nonneg_right
    (mul_nonneg (bendX_pos w).le (mul_nonneg (by norm_num) (le_max_right _ _)))

theorem bendX_upper (t : I) (w : Width) : bendX t w ≤ 3/16 := by
  have h : max (t.val-1/2) 0 ≤ 1/2 := max_le (by linarith [t.property.2]) (by norm_num)
  have k := mul_le_mul_of_nonneg_left (show 2 * max (t.val-1/2) 0 ≤ 1 by linarith)
    (bendX_pos w).le
  change w.val + (3/16 - w.val) * (2 * max (t.val-1/2) 0) ≤ _
  linarith only [k]

theorem bendY_lower (t : I) (w : Width) : 1/2 + w.val ≤ bendY t w := by
  have k := mul_le_mul_of_nonneg_right (min_le_right t.val (1/2)) (bendY_pos w).le
  unfold bendY
  linarith only [k]

theorem bendY_range (t : I) (w : Width) : bendY t w ∈ Icc (0:ℝ) 1 := by
  refine ⟨by linarith [w.property.1,bendY_lower t w],?_⟩
  exact sub_le_self _ (mul_nonneg (le_min t.property.1 (by norm_num)) (bendY_pos w).le)

theorem bend_read (t : I) (w : Width) : min (bendX t w) (bendY t w - 1/2) = w.val := by
  rcases le_total t.val (1/2) with h|h
  · have e : bendX t w = w.val := by
      unfold bendX
      rw [max_eq_right (by linarith)]
      ring
    rw [e,min_eq_left (by linarith [bendY_lower t w])]
  · have e : bendY t w - 1/2 = w.val := by
      unfold bendY
      rw [min_eq_right h]
      ring
    rw [e,min_eq_right (bendX_lower t w)]

theorem bend_inj {t s : I} {w v : Width} (hx : bendX t w = bendX s v)
    (hy : bendY t w = bendY s v) : t = s ∧ w = v := by
  have e : w = v := by
    apply Subtype.ext
    rw [← bend_read t w,hx,hy,bend_read]
  subst v
  unfold bendX at hx
  unfold bendY at hy
  have x := mul_left_cancel₀ (bendX_pos w).ne' (add_left_cancel hx)
  have y := mul_right_cancel₀ (bendY_pos w).ne' (sub_right_inj.mp hy)
  refine ⟨Subtype.ext ?_,rfl⟩
  have decomp (a : ℝ) : a = min a (1/2) + max (a - 1/2) 0 := by
    rcases le_total a (1/2) with h|h
    · rw [min_eq_left h,max_eq_right (by linarith),add_zero]
    · rw [min_eq_right h,max_eq_left (by linarith)]
      ring
  linarith only [x,y,decomp t.val,decomp s.val]

theorem bend_top (t : I) (w : Width) : bendY t w = 1 ↔ t = 0 := by
  constructor
  · intro eq
    have h : min t.val (1/2) * (1-2*w.val) = 0 := by unfold bendY at eq; linarith
    have h' := (mul_eq_zero.mp h).resolve_right (bendY_pos w).ne'
    apply Subtype.ext
    change t.val = 0
    rcases le_total t.val (1/2) with a|a
    · rwa [min_eq_left a] at h'
    · rw [min_eq_right a] at h'
      norm_num at h'
  · rintro rfl
    norm_num [bendY]

theorem bend_end (t : I) (w : Width) : bendX t w = 3/16 ↔ t = 1 := by
  constructor
  · intro eq
    have e : 2 * max (t.val-1/2) 0 = 1 := by
      apply mul_left_cancel₀ (bendX_pos w).ne'
      unfold bendX at eq
      linarith only [eq]
    apply Subtype.ext
    change t.val = 1
    simp only [max_def] at e
    split_ifs at e <;> linarith
  · rintro rfl
    norm_num [bendX]

end SurfaceConcordance.GraphBuild.Cyclic
