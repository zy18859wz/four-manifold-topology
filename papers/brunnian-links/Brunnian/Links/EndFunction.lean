module

public import Brunnian.Links.PuncturedTube
public import Brunnian.Relative.Compression

/-!
# Reparametrization of the radial end of a punctured cap

Reflecting the smooth height compression in the outer endpoint gives
a smooth increasing function which sends the origin to a positive
radius and is the identity on a whole neighborhood of the seam.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Ends

open Set Function Relative KnotUnits PeripheralEnds Radial
open scoped ContDiff

def push (r : ℝ) : ℝ := 1 - slide (1/4) 1 (1-r)

theorem push_smooth : ContDiff ℝ ∞ push :=
  contDiff_const.sub ((slide_smooth _).comp
    (contDiff_const.prodMk (contDiff_const.sub contDiff_id)))

theorem push_mono : StrictMono push := by
  have h : StrictMono (slide (1/4) 1) := by
    apply strictMono_of_deriv_pos
    intro r
    rw [(slide_deriv _ _ _).deriv,blend]
    linarith [weight_nonneg (1/4) r]
  exact fun _ _ e => sub_lt_sub_left (h (sub_lt_sub_left e 1)) 1

theorem push_fixed {r : ℝ} (hr : 3/4 ≤ r) : push r = r := by
  rw [push,slide_eq (by norm_num : (0:ℝ) < 1/4) 1 (by linarith : 1-r ≤ 1/4)]
  ring

theorem push_zero : 0 < push 0 := by
  rw [push,sub_zero]
  linarith [slide_end (by norm_num : (0:ℝ) < 1/4)
    (show (1:ℝ) ∈ Times from right_mem_Icc.mpr zero_le_one)]

theorem push_start : push 0 < 1 :=
  (push_mono zero_lt_one).trans_eq (push_fixed (by norm_num))

theorem push_onto : SurjOn push (Ioc 0 1) (Ioc (push 0) 1) := by
  intro x hx
  have e := push_fixed (r := 1) (by norm_num)
  obtain ⟨r,hr,h⟩ := intermediate_value_Icc zero_le_one push_smooth.continuous.continuousOn
    (show x ∈ Icc (push 0) (push 1) from ⟨hx.1.le,e.symm ▸ hx.2⟩)
  exact ⟨r,⟨push_mono.lt_iff_lt.mp (h.symm ▸ hx.1),hr.2⟩,h⟩

theorem inverse_exists :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ LeftInverse g push ∧ ∀ x, 3/4 ≤ x → g x = x := by
  obtain ⟨g,hg,gl⟩ := slide_inverse (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) (right_mem_Icc.mpr zero_le_one)
  let f (r : ℝ) := 1 - g (1 - r)
  have h : LeftInverse f push := by
    intro r
    simp only [f,push,sub_sub_cancel,gl _]
  exact ⟨f,contDiff_const.sub (hg.comp (contDiff_const.sub contDiff_id)),h,
    fun x hx => by simpa only [push_fixed hx] using h x⟩

def above (c : ℝ) : Region := {x ∈ cap | c < radiusToSeam x}

theorem above_zero : above 0 = cap \ belt := by
  ext x
  refine ⟨fun h => ⟨h.1,fun b => ?_⟩,fun h => ⟨h.1,radius_pos h⟩⟩
  have e : radiusToSeam x = 0 := by simp [radiusToSeam,Round.u,squareSum02,b.2.1,b.2.2]
  exact h.2.ne e.symm

theorem rad_shrink {t : ℝ} (ht : 0 ≤ t) (x : V) :
    radiusToSeam (shrink t x) = t * radiusToSeam x := by
  rw [radiusToSeam,shrink,Round.scale_u,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq ht,radiusToSeam]

theorem rad_seam {x : V} (hx : x ∈ seam) : radiusToSeam x = 1 :=
  by rw [radiusToSeam,show Round.u x = 1 from hx.2.1,Real.sqrt_one]

theorem small_iff {t : ℝ} (ht : 0 < t) {x : V} (hx : x ∈ cap) :
    x ∈ shrink t '' cap ↔ radiusToSeam x ≤ t := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [rad_shrink ht.le]
    exact mul_le_of_le_one_right ht.le
      (Real.sqrt_le_one.mpr (show Round.u z ≤ 1 from hz.2.1))
  · intro h
    refine ⟨shrink t⁻¹ x,?_,by simp [shrink,Round.scale_scale,ht.ne']⟩
    have e : radiusToSeam (shrink t⁻¹ x) ≤ 1 := by
      rw [rad_shrink (inv_pos.mpr ht).le]
      exact inv_mul_le_one_of_le₀ h ht.le
    refine ⟨Round.scale_plane _ _ hx.1,Real.sqrt_le_one.mp e,?_⟩
    change Round.v (Round.scale _ 1 x) = 1
    rw [Round.scale_v,one_pow,one_mul]
    exact hx.2.2

theorem above_pos {t : ℝ} (ht : 0 < t) : above t = cap \ shrink t '' cap := by
  ext x
  exact ⟨fun h => ⟨h.1,fun z => h.2.not_ge ((small_iff ht h.1).mp z)⟩,
    fun h => ⟨h.1,lt_of_not_ge fun e => h.2 ((small_iff ht h.1).mpr e)⟩⟩

end Brunnian.Ends
