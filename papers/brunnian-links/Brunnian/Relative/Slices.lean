module

public import Brunnian.Relative.Hemispheres

/-!
# Parallel disks and disjoint spanning balls in the double

The sphere at the parameter t lies over the point (t,0) of the base
two-disk. Its spanning ball lies in the slice with first coordinate t.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits Stereo
open scoped ContDiff

def slice (t : ℝ) : Region := {x ∈ sphere 4 | x 0 = t ∧ x 1 = 0}
def front (t : ℝ) := slice t ∩ plus
def back (t : ℝ) := slice t ∩ minus
def width (t : ℝ) : ℝ := √(1-t^2)
def q (x : V) := squareSum 0 3 x

def spanBall (t : ℝ) (x : V) := pt t (width t * ht (q x))
  (width t * amp (q x) * x 2) (width t * amp (q x) * x 0) (width t * amp (q x) * x 1)

def spanInv (t : ℝ) (y : V) := pt (y 3 / (width t + y 1)) (y 4 / (width t + y 1))
  (y 2 / (width t + y 1)) 0 0

variable {t : ℝ} {x y : V}

theorem width_pos (h : |t| < 1) : 0 < width t :=
  Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith [sq_abs t, abs_nonneg t]))

theorem width_sq (h : |t| < 1) : width t ^ 2 = 1 - t ^ 2 :=
  Real.sq_sqrt (by nlinarith [sq_abs t, abs_nonneg t])

theorem q_nonneg (x : V) : 0 ≤ q x := by rw [q, sq3]; positivity

theorem span_smooth (t : ℝ) : ContDiff ℝ ∞ (spanBall t) := by
  obtain ⟨a,b⟩ := smooth_rad (smooth_sum 0 3) q_nonneg
  change ContDiff ℝ ∞ (fun x => amp (q x)) at a
  change ContDiff ℝ ∞ (fun x => ht (q x)) at b
  rw [← contDiffOn_univ]
  apply smooth_pt
  · exact contDiffOn_const
  · exact contDiffOn_const.mul b.contDiffOn
  all_goals exact (contDiffOn_const.mul a.contDiffOn).mul (by fun_prop)

theorem span_sphere (h : |t| < 1) (x : V) : spanBall t x ∈ sphere 4 := by
  refine ⟨pt_plane _ _ _ _ _, ?_⟩
  change squareSum 0 5 (spanBall t x) = 1
  rw [spanBall, sq5]
  calc
    _ = t^2 + width t ^ 2 * (amp (q x) ^ 2 * q x + ht (q x) ^ 2) := by
      conv_rhs => arg 2; arg 2; arg 1; arg 2; rw [q, sq3]
      ring
    _ = 1 := by rw [radius (q_nonneg x), width_sq h]; ring

theorem span_den (h : |t| < 1) (x : V) :
    0 < width t + spanBall t x 1 := by
  change 0 < width t + width t * ht (q x)
  have hp := mul_pos (width_pos h) (amp_pos (q_nonneg x))
  rw [← amp_eq (q_nonneg x), mul_add, mul_one] at hp
  exact hp

theorem span_left (h : |t| < 1) (hx : x ∈ disk 3) : spanInv t (spanBall t x) = x := by
  have eq : width t + spanBall t x 1 = width t * amp (q x) := by
    change width t + width t * ht (q x) = _
    rw [← amp_eq (q_nonneg x), mul_add, mul_one]
  have hn := (mul_pos (width_pos h) (amp_pos (q_nonneg x))).ne'
  rw [spanInv, eq]
  change pt (width t * amp (q x) * x 0 / _) (width t * amp (q x) * x 1 / _)
    (width t * amp (q x) * x 2 / _) 0 0 = x
  simp only [mul_div_cancel_left₀ _ hn]
  exact unpack3 hx.1

theorem span_embedding (h : |t| < 1) : IsEmb (spanBall t) (disk 3) (sphere 4) := by
  refine ⟨fun x _ => span_sphere h x, .of_contDiff (span_smooth t), spanInv t,
    fun _ hx => span_left h hx, ?_⟩
  let U := {y : V | 0 < width t + y 1}
  have hd : ContDiff ℝ ∞ (fun y : V => width t + y 1) := by fun_prop
  have hu : IsOpen U := isOpen_lt continuous_const hd.continuous
  have hn : ∀ y ∈ U, width t + y 1 ≠ 0 := fun y hy => (show 0 < width t + y 1 from hy).ne'
  have hs : ContDiffOn ℝ ∞ (spanInv t) U := by
    apply smooth_pt
    all_goals first | exact contDiffOn_const | exact ContDiffOn.div (by fun_prop) hd.contDiffOn hn
  rintro _ ⟨x, _, rfl⟩
  exact ⟨U, hu, span_den h x, _, hs, fun _ _ => rfl⟩

theorem span_on_face (t : ℝ) (hx : x ∈ sphere 2) :
    spanBall t x = pt t 0 (width t * x 2) (width t * x 0) (width t * x 1) := by
  have he : q x = 1 := hx.2
  norm_num [spanBall, he, ht, amp]

theorem span_image (h : |t| < 1) : spanBall t '' sphere 2 = slice t := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨span_sphere h x, rfl, ?_⟩
    rw [span_on_face t hx]; rfl
  · rintro ⟨hy, h0, h1⟩
    have hn := (width_pos h).ne'
    let x := pt (y 3 / width t) (y 4 / width t) (y 2 / width t) 0 0
    have hx : x ∈ sphere 2 := by
      constructor
      · intro j hj
        unfold x pt
        split_ifs <;> first | rfl | omega
      · have he := Round.sum hy
        rw [Round.u, Round.v, squareSum02, squareSum25, h0, h1] at he
        rw [sq3]
        change (y 3 / width t)^2 + (y 4 / width t)^2 + (y 2 / width t)^2 = _
        field_simp
        nlinarith [width_sq h]
    refine ⟨x, hx, ?_⟩
    rw [span_on_face t hx]
    change pt t 0 (width t * (y 2 / width t)) (width t * (y 3 / width t))
      (width t * (y 4 / width t)) = _
    rw [mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn, ← h0, ← h1]
    exact unpack hy.1

theorem span_height (t : ℝ) (x : V) : spanBall t x 2 = width t * amp (q x) * x 2 := rfl

theorem span_plus_iff (h : |t| < 1) (x : V) :
    spanBall t x ∈ plus ↔ 0 ≤ x 2 := by
  rw [plus_iff, span_height]
  exact ⟨fun p => nonneg_of_mul_nonneg_right p.2 (mul_pos (width_pos h) (amp_pos (q_nonneg x))),
    fun p => ⟨span_sphere h x, mul_nonneg (mul_pos (width_pos h) (amp_pos (q_nonneg x))).le p⟩⟩

theorem span_front (h : |t| < 1) : spanBall t '' curved = front t := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(span_image h).le (mem_image_of_mem _ hx.1), (span_plus_iff h x).mpr hx.2⟩
  · rintro ⟨hy, hp⟩
    obtain ⟨x, hx, rfl⟩ := (span_image h).ge hy
    exact ⟨x, ⟨hx, (span_plus_iff h x).mp hp⟩, rfl⟩

theorem mirror_front (t : ℝ) : mirror '' front t = back t := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hp⟩, rfl⟩
    exact ⟨⟨mirror_sphere hx.1, hx.2⟩, mirror_plus hp⟩
  · rintro ⟨hy, hm⟩
    exact ⟨mirror y, ⟨⟨mirror_sphere hy.1, hy.2⟩, mirror_minus hm⟩, mirror_twice hy.1⟩

theorem slice_split (t : ℝ) : front t ∪ back t = slice t := by
  rw [front, back, ← inter_union_distrib_left, union]
  exact inter_eq_self_of_subset_left (fun _ h => h.1)

end Brunnian.Relative

