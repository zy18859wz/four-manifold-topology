module

public import Brunnian.Germs.Comparison
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Oriented reference charts at every point of the core

The two rotations act on the sphere factor, keeping the entire normal
plane fixed. Their paths can be extended over the pair. Every point
of the core is the center of a reference chart of either sign.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Germs
open Set Function Filter Topology KnotUnits Stereo Real
open scoped ContDiff

/-- Rotate the first two coordinates of the sphere factor. -/
def tilt (a : ℝ) (x : V) : V :=
  pt (x 0) (x 1) (cos a * x 2 - sin a * x 3)
    (sin a * x 2 + cos a * x 3) (x 4)

/-- Rotate the last two coordinates of the sphere factor. -/
def sweep (b : ℝ) (x : V) : V :=
  pt (x 0) (x 1) (x 2) (cos b * x 3 - sin b * x 4)
    (sin b * x 3 + cos b * x 4)

def turn (a b : ℝ) := sweep b ∘ tilt a

variable {x : V} {s : ℝ}

theorem tilt_smooth : ContDiff ℝ ∞ (fun z : ℝ × V => tilt z.1 z.2) := by
  apply contDiff_pi.mpr
  intro i
  unfold tilt pt
  split_ifs <;> fun_prop

theorem sweep_smooth : ContDiff ℝ ∞ (fun z : ℝ × V => sweep z.1 z.2) := by
  apply contDiff_pi.mpr
  intro i
  unfold sweep pt
  split_ifs <;> fun_prop

theorem turn_smooth (a b : ℝ) : ContDiff ℝ ∞ (fun z : ℝ × V => turn (z.1*a) (z.1*b) z.2) := by
  have t : ContDiff ℝ ∞ (fun z : ℝ × V => tilt (z.1*a) z.2) :=
    by simpa only [comp_def] using (tilt_smooth.comp (show ContDiff ℝ ∞ (fun z : ℝ × V => (z.1*a,z.2)) by fun_prop))
  have d : ContDiff ℝ ∞ (fun z : ℝ × V => z.1*b) := by fun_prop
  simpa only [turn, comp_def] using (sweep_smooth.comp (d.prodMk t))

theorem tilt_maps (a : ℝ) : MapsTo (tilt a) cap cap := by
  intro y hy
  refine ⟨pt_plane _ _ _ _ _,?_,?_⟩
  · simpa [tilt,pt,squareSum02] using hy.2.1
  · have e := hy.2.2
    rw [squareSum25] at e ⊢
    change (cos a * y 2 - sin a * y 3)^2 + (sin a * y 2 + cos a * y 3)^2 + y 4^2 = _
    linear_combination e + (y 2^2 + y 3^2) * cos_sq_add_sin_sq a

theorem sweep_maps (a : ℝ) : MapsTo (sweep a) cap cap := by
  intro y hy
  refine ⟨pt_plane _ _ _ _ _,?_,?_⟩
  · simpa [sweep,pt,squareSum02] using hy.2.1
  · have e := hy.2.2
    rw [squareSum25] at e ⊢
    change y 2^2 + (cos a * y 3 - sin a * y 4)^2 + (sin a * y 3 + cos a * y 4)^2 = _
    linear_combination e + (y 3^2 + y 4^2) * cos_sq_add_sin_sq a

theorem tilt_inv (a : ℝ) (hx : x ∈ cap) : tilt (-a) (tilt a x) = x := by
  change pt (x 0) (x 1)
    (cos (-a) * (cos a * x 2 - sin a * x 3) - sin (-a) * (sin a * x 2 + cos a * x 3))
    (sin (-a) * (cos a * x 2 - sin a * x 3) + cos (-a) * (sin a * x 2 + cos a * x 3))
    (x 4) = x
  apply Eq.trans _ (unpack hx.1)
  rw [cos_neg,sin_neg]
  congr 1
  · linear_combination x 2 * cos_sq_add_sin_sq a
  · linear_combination x 3 * cos_sq_add_sin_sq a

theorem sweep_inv (a : ℝ) (hx : x ∈ cap) : sweep (-a) (sweep a x) = x := by
  change pt (x 0) (x 1) (x 2)
    (cos (-a) * (cos a * x 3 - sin a * x 4) - sin (-a) * (sin a * x 3 + cos a * x 4))
    (sin (-a) * (cos a * x 3 - sin a * x 4) + cos (-a) * (sin a * x 3 + cos a * x 4)) = x
  apply Eq.trans _ (unpack hx.1)
  rw [cos_neg,sin_neg]
  congr 1
  · linear_combination x 3 * cos_sq_add_sin_sq a
  · linear_combination x 4 * cos_sq_add_sin_sq a

theorem turn_zero (hx : x ∈ cap) : turn 0 0 x = x := by
  have e : tilt 0 x = x := by simpa [tilt] using unpack hx.1
  rw [turn,comp_apply,e]
  simpa [sweep] using unpack hx.1

theorem turn_diff (a b : ℝ) : IsDiff (turn a b) cap cap := by
  have t (a : ℝ) : ContDiff ℝ ∞ (tilt a) :=
    by simpa only [comp_def] using (tilt_smooth.comp (show ContDiff ℝ ∞ (fun x : V => (a,x)) by fun_prop))
  have r (b : ℝ) : ContDiff ℝ ∞ (sweep b) :=
    by simpa only [comp_def] using (sweep_smooth.comp (show ContDiff ℝ ∞ (fun x : V => (b,x)) by fun_prop))
  refine ⟨⟨(sweep_maps b).comp (tilt_maps a),.of_contDiff ((r b).comp (t a)),
    tilt (-a) ∘ sweep (-b),?_,.of_contDiff ((t (-a)).comp (r (-b)))⟩,?_⟩
  · intro y hy
    simp only [turn,comp_apply,sweep_inv b (tilt_maps a hy),tilt_inv a hy]
  · intro y hy
    refine ⟨_,tilt_maps (-a) (sweep_maps (-b) hy),?_⟩
    have h := tilt_inv (-a) (sweep_maps (-b) hy)
    have k := sweep_inv (-b) hy
    rw [neg_neg] at h k
    rw [turn,comp_apply,h,k]

theorem turn_belt (a b : ℝ) : turn a b '' belt = belt := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨(turn_diff a b).maps hy.1,hy.2⟩
  · intro h
    obtain ⟨y,hy,rfl⟩ := (turn_diff a b).onto h.1
    exact ⟨y,⟨hy,h.2⟩,rfl⟩

theorem angle (u v : ℝ) (e : u^2 + v^2 = 1) : ∃ a : ℝ, cos a = u ∧ sin a = v := by
  have c := cos_arccos (show -1 ≤ u by nlinarith [sq_nonneg v]) (show u ≤ 1 by nlinarith [sq_nonneg v])
  have h : sin (arccos u) = |v| := by
    rw [sin_arccos,show 1-u^2 = v^2 by linarith,Real.sqrt_sq_eq_abs]
  rcases le_total 0 v with p|p
  · exact ⟨arccos u,c,by rw [h,abs_of_nonneg p]⟩
  · exact ⟨-arccos u,by rw [cos_neg,c],by rw [sin_neg,h,abs_of_nonpos p,neg_neg]⟩

theorem angles {u v w : ℝ} (e : u^2 + v^2 + w^2 = 1) :
    ∃ a b : ℝ, cos a = u ∧ cos b * sin a = v ∧ sin b * sin a = w := by
  let z := √(v^2+w^2)
  have h : z^2 = v^2+w^2 := Real.sq_sqrt (by positivity)
  obtain ⟨a,c,s⟩ := angle u z (by linarith)
  rcases eq_or_ne z 0 with r|r
  · have hv : v = 0 := by rw [r] at h; nlinarith [sq_nonneg w]
    have hw : w = 0 := by rw [r] at h; nlinarith [sq_nonneg v]
    exact ⟨a,0,c,by rw [s,r,mul_zero,hv],by rw [s,r,mul_zero,hw]⟩
  obtain ⟨b,p,q⟩ := angle (v/z) (w/z) (by field_simp; linarith)
  exact ⟨a,b,c,by rw [s,p,div_mul_cancel₀ _ r],by rw [s,q,div_mul_cancel₀ _ r]⟩

/-- The same two angles suffice to reach any prescribed point
from either pole after choosing the corresponding coordinates. -/
theorem turn_transitive (hs : s^2 = 1) (hx : x ∈ belt) :
    ∃ a b : ℝ, turn a b (pt 0 0 s 0 0) = x := by
  have e := hx.1.2.2
  rw [squareSum25] at e
  obtain ⟨a,b,h,p,q⟩ := angles (u := x 2 * s) (v := x 3 * s) (w := x 4 * s)
    (by rw [mul_pow,mul_pow,mul_pow,hs]; simpa)
  refine ⟨a,b,?_⟩
  change pt 0 0 (cos a * s - sin a * 0)
    (cos b * (sin a * s + cos a * 0) - sin b * 0)
    (sin b * (sin a * s + cos a * 0) + cos b * 0) = x
  apply Eq.trans _ (unpack hx.1.1)
  simp only [hx.2.1,hx.2.2,mul_zero,add_zero,sub_zero,← mul_assoc,h,p,q]
  simp [mul_assoc,← pow_two,hs]

end Brunnian.Germs
