module

public import Brunnian.Bing.Frame

/-!
# Positive normals to the meridional three-spheres

A regular defining function along an embedded ball specifies a
coorientation in the ambient sphere. Rotation into the normal plane
provides an explicit tangent curve on which its derivative is one.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function Real KnotUnits KnotUnits.Stereo
open scoped ContDiff

/-- A regular defining function along a hypersurface of S⁴.
The last condition witnesses the nonzero differential on TₓS⁴. -/
structure Coorients (F : V → ℝ) (B : Region) : Prop where
  smooth : ContDiff ℝ ∞ F
  zero : ∀ x ∈ B, F x = 0
  regular : ∀ x ∈ B, ∃ γ : ℝ → V, γ 0 = x ∧ ContDiff ℝ ∞ γ ∧
    (∀ t, γ t ∈ sphere 4) ∧ HasDerivAt (F ∘ γ) 1 0

def positiveNormal (θ : ℝ) (x : V) (t : ℝ) : V :=
  pt (cos t*x 0 - sin t*sin θ) (cos t*x 1 + sin t*cos θ)
    (cos t*x 2) (cos t*x 3) (cos t*x 4)

theorem coorients {θ : ℝ} {B : Region} (hb : B ⊆ meridianSphere θ) : Coorients (across θ) B := by
  refine ⟨smooth_across _,fun _ hx => (hb hx).2,?_⟩
  intro x hx
  have he := (hb hx).2
  have hm := (hb hx).1
  unfold across at he
  refine ⟨positiveNormal θ x,?_,?_,?_,?_⟩
  · simpa only [positiveNormal,cos_zero,sin_zero,zero_mul,one_mul,sub_zero,add_zero]
      using unpack hm.1
  · apply smooth_code <;> fun_prop
  · intro t
    have hu := hm.2
    rw [Round.add_uv,Round.u,Round.v,squareSum02,squareSum25] at hu
    refine ⟨pt_plane _ _ _ _ _,?_⟩
    rw [positiveNormal,sq5]
    linear_combination (cos t)^2 * hu + (sin t)^2 * sin_sq_add_cos_sq θ +
      2 * cos t * sin t * he + sin_sq_add_cos_sq t
  · have e : across θ ∘ positiveNormal θ x = Real.sin := by
      funext t
      change cos θ*(cos t*x 1 + sin t*cos θ)-sin θ*(cos t*x 0 - sin t*sin θ) = sin t
      linear_combination cos t * he + sin t * sin_sq_add_cos_sq θ
    rw [e]
    simpa using Real.hasDerivAt_sin 0

end Brunnian.Bing
