module

public import Brunnian.Relative.Compression

/-!
# Increasing a radial variable by a small smooth compression

Use the integral cut-off of Relative.Compression after reflection. Both
the new initial height and the bound on the support can be prescribed.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube

open Set Function
open scoped ContDiff

structure Rise where
  f : ℝ → ℝ
  g : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  inverse : ContDiff ℝ ∞ g
  left : LeftInverse g f
  mono : StrictMono f
  positive : 0 < f 0
  grows : ∀ s, s ≤ f s

namespace Rise

variable {R a s t : ℝ}

theorem prescribed (hr : 0 < R) (ha : R < a) :
    ∃ (p : Rise) (r : ℝ), p.f 0 = R ∧ r < a ∧ ∀ s, r ≤ s → p.f s = s := by
  have ap := hr.trans ha
  let ε := (a-R)/(4*a)
  have ep : 0 < ε := div_pos (sub_pos.mpr ha) (by positivity)
  have bound : 4*a*ε = a-R := mul_div_cancel₀ _ (by positivity)
  have el : ε < 1 := by unfold ε; rw [div_lt_iff₀ (by positivity)]; linarith
  let v (t : ℝ) := a*(1-slide ε t 1)
  have cv : Continuous v := continuous_const.mul
    (continuous_const.sub ((slide_smooth ε).continuous.comp (continuous_id.prodMk continuous_const)))
  have p₀ : v 0 ≤ R := by simp [v,slide_start,hr.le]
  have p₁ : R ≤ v 1 := by
    have k := slide_end ep (right_mem_Icc.mpr zero_le_one)
    unfold v
    nlinarith only [bound,mul_pos ap ep,mul_le_mul_of_nonneg_left k ap.le]
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 from zero_le_one) cv.continuousOn
    (show R ∈ Icc (v 0) (v 1) from ⟨p₀,p₁⟩)
  have m : StrictMono (slide ε t) := by
    refine strictMono_of_deriv_pos fun z => ?_
    rw [(slide_deriv ε t z).deriv]
    obtain ⟨b,c⟩ := blend_bounds ep el ht
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr c) (mul_nonneg b (weight_nonneg _ z))
  obtain ⟨k,hk,lk⟩ := slide_inverse ep el ht
  let f (s : ℝ) := a*(1-slide ε t (1-s/a))
  let g (s : ℝ) := a*(1-k (1-s/a))
  have hf : ContDiff ℝ ∞ (slide ε t) := (slide_smooth ε).comp (contDiff_const.prodMk contDiff_id)
  have fix (s : ℝ) (h : a*(1-ε) ≤ s) : f s = s := by
    have z : 1-ε ≤ s/a := (le_div_iff₀ ap).mpr (by linarith)
    unfold f
    rw [slide_eq ep _ (by linarith : 1-s/a ≤ ε)]
    field_simp
    ring
  have initial : f 0 = R := by rw [show f 0 = v t by simp [v,f],e]
  have inc (s : ℝ) : s ≤ f s := by
    by_cases h : a*(1-ε) ≤ s
    · exact (fix s h).ge
    have w : s/a ≤ 1 := (div_le_one ap).mpr (by nlinarith [mul_pos ap ep])
    have u := (slide_between ep el ht (sub_nonneg.mpr w)).2
    have q := mul_le_mul_of_nonneg_left u ap.le
    rw [mul_sub,mul_one,mul_div_cancel₀ _ ap.ne'] at q
    unfold f
    linarith
  have identity (z : ℝ) : 1 - a*(1-z)/a = z := by field_simp; ring
  have l : LeftInverse g f := by
    intro z
    unfold g f
    rw [identity,lk]
    field_simp
    ring
  have i : StrictMono f := by
    intro x y u
    exact mul_lt_mul_of_pos_left
      (sub_lt_sub_left (m (sub_lt_sub_left (div_lt_div_of_pos_right u ap) 1)) 1) ap
  exact ⟨⟨f,g,by unfold f; fun_prop,by unfold g; fun_prop,l,i,hr.trans_eq initial.symm,inc⟩,
    _,initial,by nlinarith [mul_pos ap ep],fix⟩

variable (p : Rise)

theorem pos (hs : 0 ≤ s) : 0 < p.f s := p.positive.trans_le (p.mono.monotone hs)

theorem range (hs : p.f 0 ≤ s) : ∃ t, 0 ≤ t ∧ p.f t = s := by
  have a := p.positive.le.trans hs
  obtain ⟨z,hz,e⟩ := intermediate_value_Icc a p.smooth.continuous.continuousOn
    (show s ∈ Icc (p.f 0) (p.f s) from ⟨hs,p.grows s⟩)
  exact ⟨z,hz.1,e⟩

theorem right (hs : p.f 0 ≤ s) : p.f (p.g s) = s := by
  obtain ⟨z,_,rfl⟩ := p.range hs
  rw [p.left]

theorem back_nonneg (hs : p.f 0 ≤ s) : 0 ≤ p.g s :=
  p.mono.le_iff_le.mp (hs.trans_eq (p.right hs).symm)

theorem back_pos (hs : p.f 0 < s) : 0 < p.g s :=
  p.mono.lt_iff_lt.mp (hs.trans_eq (p.right hs.le).symm)

def path (t s : ℝ) := (1-t)*s + t*p.f s

theorem path_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => p.path z.1 z.2) := by
  have h := p.smooth
  unfold path
  fun_prop

theorem path_bounds (ht : t ∈ Times) (s : ℝ) :
    s ≤ p.path t s ∧ p.path t s ≤ p.f s := by
  unfold path
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (p.grows s) ht.1]
  · linarith only [mul_le_mul_of_nonneg_left (p.grows s) (sub_nonneg.mpr ht.2)]

theorem path_same (t : ℝ) (hs : p.f s = s) : p.path t s = s := by
  rw [path,hs]; ring

end Rise
end Brunnian.Relative.Tube
