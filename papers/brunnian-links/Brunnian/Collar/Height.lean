module

public import Brunnian.Relative.Compression

/-!
# A smooth self-embedding of the interval moving one endpoint

Reflect the height compression of the disk argument and rescale it to
an arbitrarily short part of the collar. The identity is preserved on
a neighborhood of the top, and the inverse on the image is smooth.
-/

@[expose] public section
noncomputable section
namespace Brunnian.SmoothCollar

open Set Function Relative
open scoped ContDiff

structure Profile where
  f : ℝ → ℝ
  g : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  inverse : ContDiff ℝ ∞ g
  left : LeftInverse g f
  mono : StrictMono f
  positive : 0 < f 0
  top : ∀ s, 3/4 ≤ s → f s = s

namespace Profile

theorem exists_small {a : ℝ} (ha : 0 < a) (ht : a ≤ 1) :
    ∃ p : Profile, EqOn p.f id (Ici a) := by
  have pos : (0:ℝ) < 1/4 := by norm_num
  have lt : (1:ℝ)/4 < 1 := by norm_num
  have ht' : (1:ℝ) ∈ Times := right_mem_Icc.mpr zero_le_one
  let v := slide (1/4) 1
  have hv : ContDiff ℝ ∞ v := (slide_smooth _).comp (contDiff_const.prodMk contDiff_id)
  have mv : StrictMono v := by
    refine strictMono_of_deriv_pos fun x => ?_
    rw [show deriv v x = _ from (slide_deriv (1/4) 1 x).deriv]
    obtain ⟨h₀,h₁⟩ := blend_bounds pos lt ht'
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr h₁) (mul_nonneg h₀ (weight_nonneg _ x))
  obtain ⟨w,hw,wv⟩ := slide_inverse pos lt ht'
  let f (s : ℝ) := a * (1 - v (1 - s/a))
  let g (s : ℝ) := a * (1 - w (1 - s/a))
  have cancel (x : ℝ) : 1 - a * (1 - x) / a = x := by field_simp; ring
  have hfg : LeftInverse g f := by
    intro x
    unfold g f
    rw [cancel]
    change a * (1 - w (slide (1/4) 1 (1 - x/a))) = x
    rw [wv]
    field_simp
    ring
  have mono : StrictMono f := by
    intro x y h
    exact mul_lt_mul_of_pos_left
      (sub_lt_sub_left (mv (sub_lt_sub_left (div_lt_div_of_pos_right h ha) 1)) 1) ha
  have hp : 0 < f 0 := by
    unfold f
    rw [zero_div,sub_zero]
    have b : v 1 ≤ 3 * (1/4) := slide_end pos ht'
    exact mul_pos ha (sub_pos.mpr (by linarith))
  have fixed (s : ℝ) (hs : 3*a/4 ≤ s) : f s = s := by
    have h : 1 - s/a ≤ 1/4 := by
      have : (3:ℝ)/4 ≤ s/a := (le_div_iff₀ ha).mpr (by linarith)
      linarith
    unfold f
    rw [show v (1 - s/a) = 1 - s/a from slide_eq pos 1 h]
    field_simp
    ring
  exact ⟨⟨f,g,by unfold f; fun_prop,by unfold g; fun_prop,hfg,mono,hp,
    fun x hx => fixed x (by linarith)⟩,fun x hx => fixed x (by
      change a ≤ x at hx
      linarith)⟩

variable (p : Profile) {s t : ℝ}

theorem inv_top (h : 3/4 ≤ s) : p.g s = s :=
  (congrArg p.g (p.top s h).symm).trans (p.left s)

theorem end_eq : p.f 1 = 1 := p.top _ (by norm_num)

theorem maps (hs : s ∈ Times) : p.f s ∈ Times :=
  ⟨p.positive.le.trans (p.mono.monotone hs.1),(p.mono.monotone hs.2).trans_eq p.end_eq⟩

theorem pos (hs : s ∈ Times) : 0 < p.f s := p.positive.trans_le (p.mono.monotone hs.1)

theorem range (hs : s ∈ Times) (large : p.f 0 < s) :
    ∃ t ∈ Times, 0 < t ∧ p.f t = s := by
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    p.smooth.continuous.continuousOn (show s ∈ Icc (p.f 0) (p.f 1) from
      ⟨large.le,hs.2.trans_eq p.end_eq.symm⟩)
  exact ⟨t,ht,p.mono.lt_iff_lt.mp (large.trans_eq e.symm),e⟩

def path (t s : ℝ) := (1-t)*s + t*p.f s

theorem path_smooth : ContDiff ℝ ∞ (fun x : ℝ × ℝ => p.path x.1 x.2) := by
  have hf := p.smooth
  unfold path
  fun_prop

theorem path_maps (ht : t ∈ Times) (hs : s ∈ Times) : p.path t s ∈ Times := by
  have a := sub_nonneg.mpr ht.2
  exact ⟨add_nonneg (mul_nonneg a hs.1) (mul_nonneg ht.1 (p.pos hs).le),
    (add_le_add (mul_le_of_le_one_right a hs.2)
      (mul_le_of_le_one_right ht.1 (p.maps hs).2)).trans_eq (by ring)⟩

theorem path_pos (ht : t ∈ Times) (hs : s ∈ Times) (h : 0 < s) : 0 < p.path t s := by
  by_cases a : t = 0
  · simp [path,a,h]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hs.1)
    (mul_pos (ht.1.lt_of_ne (Ne.symm a)) (p.pos hs))

theorem path_top (t : ℝ) (hs : 3/4 ≤ s) : p.path t s = s := by
  rw [path,p.top s hs]; ring

end Profile
end Brunnian.SmoothCollar
