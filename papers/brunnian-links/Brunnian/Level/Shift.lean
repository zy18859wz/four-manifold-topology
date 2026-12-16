module

public import Brunnian.Level.Sard
public import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Localized perturbations of maps into the complex plane

Keep the real part fixed. Subtract an imaginary perturbation
controlled by the square of the cutoff.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Level
open Set Function Filter Topology Manifold Appendix
open scoped Manifold ContDiff

variable {d : ℕ} {G : S d → ℂ} {ρ : S d → ℝ}

def shift (G : S d → ℂ) (ρ : S d → ℝ) (t : ℝ) (x : S d) :=
  G x - (t * (ρ x * ρ x)) • Complex.I

theorem shift_im (G : S d → ℂ) (ρ : S d → ℝ) (t : ℝ) :
    (fun x => (shift G ρ t x).im) = fun x => (G x).im - t * (ρ x * ρ x) := by
  funext x
  simp [shift,Complex.real_smul]

theorem shift_smooth (hG : ContMDiff (𝓡 d) 𝓘(ℝ,ℂ) ∞ G)
    (hρ : ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ ρ) (t : ℝ) :
    ContMDiff (𝓡 d) 𝓘(ℝ,ℂ) ∞ (shift G ρ t) := by
  have hc : ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ (fun x => t * (ρ x * ρ x)) :=
    contMDiff_const.mul (hρ.mul hρ)
  exact hG.sub (hc.smul contMDiff_const)

theorem shift_bound (G : S d → ℂ) {x : S d} (hx : ρ x ∈ Icc 0 1) (t : ℝ) :
    dist (shift G ρ t x) (G x) ≤ |t| := by
  rw [shift,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    Complex.norm_I,mul_one,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (abs_nonneg t) ((mul_le_of_le_one_right hx.1 hx.2).trans hx.2)

theorem shift_transverse (sard : ScalarSard)
    (hG : ContMDiff (𝓡 d) 𝓘(ℝ,ℂ) ∞ G)
    (hρ : ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ ρ)
    (hr : ∀ p, ρ p = 0 → TransverseAt G p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, |t| < ε ∧ ∀ x, TransverseAt (shift G ρ t) x := by
  obtain ⟨t,ht,reg⟩ := perturb sard (smooth_im hG) hρ (fun p h => (hr p h).2) hε
  refine ⟨t,ht,fun x => ⟨shift_smooth hG hρ t x,?_⟩⟩
  intro hx
  rw [shift_im]
  exact reg x ((congrFun (shift_im G ρ t) x).symm.trans hx)

end Brunnian.Level
