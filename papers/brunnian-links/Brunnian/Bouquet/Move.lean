module

public import Brunnian.Bouquet.Gauge

/-!
# Lifting the radial deformation

A positive denominator expands the distance from the center in
the orbit half-plane. At the boundary of the half-plane the action
on the orthogonal Euclidean factor collapses to the zero vector.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set
open scoped OnePoint

variable {n m : ℕ} {i : Fin m} {p : Space n} {t : unitInterval} {s : ℝ}

def radius (s : ℝ) (p : Space n) : ℝ := 1 + (‖p.2‖ - 1) / s

def dilate (i : Fin m) (s : ℝ) (p : Space n) : Space n :=
  (center i + (p.1 - center i) / s, (radius s p / ‖p.2‖) • p.2)

@[simp] theorem radius_one (p : Space n) : radius 1 p = ‖p.2‖ := by
  simp [radius]

@[simp] theorem dilate_one (i : Fin m) (p : Space n) : dilate i 1 p = p := by
  ext1
  · simp [dilate]
  · by_cases h : p.2 = 0
    · simp [dilate,h]
    simp [dilate,div_self (norm_ne_zero_iff.mpr h)]

theorem factor_floor (i : Fin m) (t : unitInterval) (p : Space n) :
    1 - ‖p.2‖ ≤ factor i t p :=
  le_min (sub_le_self _ (norm_nonneg _))
    ((gauge_le.mp (le_refl (gauge i p))).1.2.trans (le_max_right _ _))

theorem radius_nonneg (hs : 0 < s) (hb : 1 - ‖p.2‖ ≤ s) : 0 ≤ radius s p := by
  have e : -1 ≤ (‖p.2‖ - 1) / s := (le_div_iff₀ hs).mpr (by linarith)
  unfold radius
  linarith

theorem radius_zero (h : p.2 = 0) (i : Fin m) (t : unitInterval) :
    radius (factor i t p) p = 0 := by
  have e := factor_floor i t p
  rw [h,norm_zero,sub_zero] at e
  rw [le_antisymm (factor_bound ..) e,radius_one,h,norm_zero]

theorem dilate_norm (hs : 0 < factor i t p) :
    ‖(dilate i (factor i t p) p).2‖ = radius (factor i t p) p := by
  by_cases h : p.2 = 0
  · simp [dilate,radius_zero h,h]
  have h₀ := radius_nonneg hs (factor_floor i t p)
  rw [dilate,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg h₀ (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

theorem dilate_offset (i : Fin m) (s : ℝ) (p : Space n) :
    (dilate i s p).1 - center i = (p.1 - center i) / s := by
  simp [dilate]

theorem dilate_gauge (hs : 0 < factor i t p) :
    gauge i (dilate i (factor i t p) p) = gauge i p / factor i t p := by
  have e : center i - (dilate i (factor i t p) p).1 = (center i - p.1) / factor i t p := by
    rw [← neg_sub, dilate_offset, ← neg_div, neg_sub]
  have a : 1 - radius (factor i t p) p = (1 - ‖p.2‖) / factor i t p := by
    rw [radius,sub_add_cancel_left,← neg_div,neg_sub]
  unfold gauge
  rw [dilate_norm hs,a,dilate_offset,e]
  simp only [← max_div_div_right hs.le,zero_div,ite_div]

theorem dilate_band (h : p.1 ∈ band i) (hs : 0 < factor i t p) :
    (dilate i (factor i t p) p).1 ∈ band i := by
  have v : gauge i (dilate i (factor i t p) p) ≤ 1 := by
    rw [dilate_gauge hs]
    exact (div_le_one hs).mpr (gauge_factor h t)
  exact (gauge_le.mp v).2

theorem dilate_outside (h : p.1 ∈ band i) (hs : 0 < factor i t p)
    (ho : (p : OnePoint (Space n)) ∈ outside n m) :
    (↑(dilate i (factor i t p) p) : OnePoint (Space n)) ∈ outside n m := by
  apply mem_outside.mpr
  intro j hj hq
  have hj' := center_unique (i := i) (j := j) (hj ▸ dilate_band h hs)
  subst j
  have e := dilate_offset i (factor i t p) p
  rw [hj,sub_self] at e
  rw [dilate_norm hs, radius] at hq
  have a : p.1 = center i := sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right hs.ne')
  apply mem_outside.mp ho i a
  have b : (‖p.2‖ - 1) / factor i t p = 0 := by linarith
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp b).resolve_right hs.ne')

theorem dilate_end (h : p.1 ∈ band i) (hs : 0 < factor i 1 p) :
    (dilate i (factor i 1 p) p).2 = 0 ∨ wall m (dilate i (factor i 1 p) p).1 := by
  apply (gauge_eq (dilate_band h hs)).mp
  rw [dilate_gauge hs,← factor_end h,div_self hs.ne']

end Brunnian.Bouquet
