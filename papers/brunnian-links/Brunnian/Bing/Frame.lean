module

public import Brunnian.Units.Stereo
public import Brunnian.Geometry.Ambient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.LinearCombination

/-!
# Coordinates for the four parallel spheres of the Bing pattern

The normal plane is on coordinates 0 and 1. In a rotated frame the
coordinate along the diameter is `along` and its positive normal is
`across`. The great three-sphere `meridianSphere` contains a whole
diameter and both of the corresponding radial balls.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function Real KnotUnits KnotUnits.Stereo
open scoped ContDiff

section Smooth

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem smooth_pair {f : E → F} {g : E → G} {S : Set E} (hf : SmoothOn f S)
    (hg : SmoothOn g S) : SmoothOn (fun x => (f x,g x)) S := by
  intro x hx
  obtain ⟨U,hu,xu,a,ha,ea⟩ := hf _ hx
  obtain ⟨W,hw,xw,b,hb,eb⟩ := hg _ hx
  exact ⟨U ∩ W,hu.inter hw,⟨xu,xw⟩,fun y => (a y,b y),
    (ha.mono inter_subset_left).prodMk (hb.mono inter_subset_right),
    fun _ hy => Prod.ext (ea ⟨hy.1,hy.2.1⟩) (eb ⟨hy.1,hy.2.2⟩)⟩

theorem smooth_code {a b c d e : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (hd : ContDiff ℝ ∞ d) (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (fun x => pt (a x) (b x) (c x) (d x) (e x)) := by
  apply contDiff_pi.mpr
  intro i
  by_cases h : i.val = 0
  · simpa [pt,h] using ha
  by_cases h₁ : i.val = 1
  · simpa [pt,h₁] using hb
  by_cases h₂ : i.val = 2
  · simpa [pt,h₂] using hc
  by_cases h₃ : i.val = 3
  · simpa [pt,h₃] using hd
  by_cases h₄ : i.val = 4
  · simpa [pt,h₄] using he
  · simp only [pt,h,h₁,h₂,h₃,h₄,↓reduceIte]
    exact contDiff_const

theorem smooth_eval {S : Set E} {f : E → F} {g : F → G}
    (hg : ContDiff ℝ ∞ g) (hf : SmoothOn f S) : SmoothOn (g ∘ f) S :=
  (SmoothOn.of_contDiff hg).comp hf (mapsTo_univ _ _)

end Smooth

def along (θ : ℝ) (x : V) : ℝ := cos θ * x 0 + sin θ * x 1
def across (θ : ℝ) (x : V) : ℝ := cos θ * x 1 - sin θ * x 0

def ray (θ t : ℝ) (p : V) : V := pt (t * cos θ) (t * sin θ) (p 2) (p 3) (p 4)

def meridianSphere (θ : ℝ) : Region := {x ∈ sphere 4 | across θ x = 0}

def turnIn (θ : ℝ) (x : V) : V := pt (x 0 * cos θ) (x 0 * sin θ) (x 1) (x 2) (x 3)
def turnOut (θ : ℝ) (x : V) : V := pt (along θ x) (x 2) (x 3) (x 4) 0

def shadow (x : V) := pt 0 0 (x 2) (x 3) (x 4)

theorem smooth_along (θ : ℝ) : ContDiff ℝ ∞ (along θ) := by unfold along; fun_prop
theorem smooth_across (θ : ℝ) : ContDiff ℝ ∞ (across θ) := by unfold across; fun_prop

theorem smooth_ray (θ : ℝ) : ContDiff ℝ ∞ (fun z : ℝ × V => ray θ z.1 z.2) := by
  apply smooth_code <;> fun_prop

theorem smooth_shadow : ContDiff ℝ ∞ shadow := by apply smooth_code <;> fun_prop

theorem shadow_on {p : V} (hp : p ∈ belt) : shadow p = p := by
  have e := Stereo.unpack hp.1.1
  rw [hp.2.1,hp.2.2] at e
  exact e

theorem along_ray (θ t : ℝ) (p : V) : along θ (ray θ t p) = t := by
  change cos θ * (t*cos θ) + sin θ * (t*sin θ) = t
  calc
    _ = t * (cos θ ^2 + sin θ ^2) := by ring
    _ = _ := by rw [cos_sq_add_sin_sq,mul_one]

theorem across_ray (θ t : ℝ) (p : V) : across θ (ray θ t p) = 0 := by
  change cos θ * (t*sin θ) - sin θ * (t*cos θ) = 0
  ring

theorem u_ray (θ t : ℝ) (p : V) : Round.u (ray θ t p) = t^2 := by
  rw [Round.u,squareSum02]
  change (t * cos θ)^2 + (t * sin θ)^2 = t^2
  rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]

theorem v_ray (θ t : ℝ) (p : V) : Round.v (ray θ t p) = Round.v p := by
  rw [Round.v,Round.v,squareSum25,squareSum25]; rfl

theorem ray_cap {p : V} (hp : p ∈ belt) {t : ℝ} (ht : t^2 ≤ 1) (θ : ℝ) :
    ray θ t p ∈ cap := by
  refine ⟨pt_plane _ _ _ _ _,(u_ray θ t p).le.trans ht,(v_ray θ t p).trans hp.1.2.2⟩

theorem ray_belt {p : V} (hp : p ∈ belt) (θ : ℝ) : ray θ 0 p = p := by
  simpa only [ray,zero_mul,shadow] using shadow_on hp

theorem shadow_ray {p : V} (hp : p ∈ belt) (θ t : ℝ) : shadow (ray θ t p) = p :=
  shadow_on hp

theorem squares (θ : ℝ) (x : V) : along θ x ^2 + across θ x ^2 = Round.u x := by
  rw [Round.u,squareSum02]
  unfold along across
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * cos_sq_add_sin_sq θ

theorem u_of_flat {θ : ℝ} {x : V} (hx : x ∈ meridianSphere θ) :
    Round.u x = along θ x ^2 := by
  rw [← squares θ,hx.2]; ring

theorem x_of_flat {θ : ℝ} {x : V} (h : across θ x = 0) :
    x 0 = along θ x * cos θ := by
  unfold along
  unfold across at h
  linear_combination -(x 0) * cos_sq_add_sin_sq θ - sin θ * h

theorem y_of_flat {θ : ℝ} {x : V} (h : across θ x = 0) :
    x 1 = along θ x * sin θ := by
  unfold along
  unfold across at h
  linear_combination -(x 1) * cos_sq_add_sin_sq θ + cos θ * h

theorem ray_of_flat {θ : ℝ} {x : V} (hx : x ∈ meridianSphere θ) :
    ray θ (along θ x) x = x := by
  unfold ray
  rw [← x_of_flat hx.2,← y_of_flat hx.2]
  exact Stereo.unpack hx.1.1

theorem turnIn_maps (θ : ℝ) : MapsTo (turnIn θ) (sphere 3) (meridianSphere θ) := by
  intro x hx
  refine ⟨⟨pt_plane _ _ _ _ _,?_⟩,?_⟩
  · change squareSum 0 5 (turnIn θ x) = 1
    have h : squareSum 0 4 x = 1 := hx.2
    rw [sq4] at h
    rw [turnIn,sq5,mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq]
    linarith
  · change cos θ * (x 0 * sin θ) - sin θ * (x 0 * cos θ) = 0
    ring

theorem turnOut_maps (θ : ℝ) : MapsTo (turnOut θ) (meridianSphere θ) (sphere 3) := by
  intro x hx
  refine ⟨pt_plane4 _ _ _ _,?_⟩
  have h := Round.sum hx.1
  rw [u_of_flat hx,Round.v,squareSum25] at h
  change squareSum 0 4 (turnOut θ x) = 1
  rw [sq4]
  change along θ x^2 + x 2^2 + x 3^2 + x 4^2 = 1
  linarith

theorem turnIn_diff (θ : ℝ) : IsDiff (turnIn θ) (sphere 3) (meridianSphere θ) := by
  refine ⟨⟨turnIn_maps θ, .of_contDiff ?_,turnOut θ,?_,.of_contDiff ?_⟩,?_⟩
  · apply smooth_code <;> fun_prop
  · intro x hx
    have e : along θ (turnIn θ x) = x 0 := along_ray θ (x 0) (pt 0 0 (x 1) (x 2) (x 3))
    rw [turnOut,e]
    exact unpack4 hx.1
  · unfold turnOut along
    apply smooth_code <;> fun_prop
  · intro y hy
    exact ⟨turnOut θ y,turnOut_maps θ hy,ray_of_flat hy⟩

end Brunnian.Bing
