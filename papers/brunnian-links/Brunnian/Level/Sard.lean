module

public import Brunnian.Level.Calculus
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# A localized perturbation from the scalar Sard theorem

Perturb by t times the square of a cutoff. Where the cutoff vanishes,
the perturbation and its differential vanish. Elsewhere select t as
a regular value of the quotient by the squared cutoff.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Level
open Set Function Filter Topology Manifold Appendix
open scoped Manifold ContDiff

variable {d : ℕ} {f q ρ : S d → ℝ} {x : S d} {t : ℝ}

theorem regular_product (hf : ContMDiffAt (𝓡 d) 𝓘(ℝ,ℝ) ∞ f x)
    (hq : ContMDiffAt (𝓡 d) 𝓘(ℝ,ℝ) ∞ q x) (hx : f x = t) (hne : q x ≠ 0)
    (hr : Surjective (mvfderiv (𝓡 d) f x)) :
    Surjective (mvfderiv (𝓡 d) (fun y => (f y - t) * q y) x) := by
  have hs : ContMDiffAt (𝓡 d) 𝓘(ℝ,ℝ) ∞ (fun y => f y - t) x := hf.sub contMDiffAt_const
  rw [mvfderiv_fun_mul (hs.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp)),
    mvfderiv_fun_sub (hf.mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mvfderiv_const, sub_zero, hx, sub_self, zero_smul, zero_add]
  intro r
  obtain ⟨v,hv⟩ := hr (r / q x)
  exact ⟨v, by simp [hv,mul_div_cancel₀ _ hne]⟩

theorem regular_quotient (hf : ContMDiffAt (𝓡 d) 𝓘(ℝ,ℝ) ∞ f x)
    (hq : ContMDiffAt (𝓡 d) 𝓘(ℝ,ℝ) ∞ q x)
    (hne : q x ≠ 0) (hx : f x - t * q x = 0)
    (hr : ∀ p, q p ≠ 0 → f p / q p = t →
      Surjective (mvfderiv (𝓡 d) (fun y => f y / q y) p)) :
    Surjective (mvfderiv (𝓡 d) (fun y => f y - t * q y) x) := by
  have he : (fun y => f y - t * q y) =ᶠ[𝓝 x] fun y => (f y / q y - t) * q y := by
    filter_upwards [hq.continuousAt.eventually_ne hne] with y hy
    rw [sub_mul,div_mul_cancel₀ _ hy]
  have hx' : f x / q x = t := (div_eq_iff hne).mpr (sub_eq_zero.mp hx)
  rw [derivative_congr he]
  exact regular_product (hf.div₀ hq hne) hq hx' hne (hr x hne hx')

theorem unchanged (hf : ContMDiffAt (𝓡 d) 𝓘(ℝ,ℝ) ∞ f x)
    (hρ : ContMDiffAt (𝓡 d) 𝓘(ℝ,ℝ) ∞ ρ x) (hx : ρ x = 0) :
    mvfderiv (𝓡 d) (fun y => f y - t * (ρ y * ρ y)) x = mvfderiv (𝓡 d) f x := by
  have hs : ContMDiffAt (𝓡 d) 𝓘(ℝ,ℝ) ∞ (fun y => ρ y * ρ y) x := hρ.mul hρ
  have ht : ContMDiffAt (𝓡 d) 𝓘(ℝ,ℝ) ∞ (fun y => t * (ρ y * ρ y)) x :=
    contMDiffAt_const.mul hs
  have hd := hρ.mdifferentiableAt (by simp)
  rw [mvfderiv_fun_sub (hf.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp)),
    mvfderiv_fun_mul mdifferentiableAt_const (hs.mdifferentiableAt (by simp)),
    mvfderiv_fun_mul hd hd, mvfderiv_const]
  simp [hx]

theorem perturb (sard : ScalarSard)
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ f) (hρ : ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ ρ)
    (hr : ∀ p, ρ p = 0 → f p = 0 → Surjective (mvfderiv (𝓡 d) f p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, |t| < ε ∧ ∀ x, f x - t * (ρ x * ρ x) = 0 →
      Surjective (mvfderiv (𝓡 d) (fun y => f y - t * (ρ y * ρ y)) x) := by
  let q (p : S d) := ρ p * ρ p
  have hq : ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ q := hρ.mul hρ
  obtain ⟨t,ht,reg⟩ := sard {x | q x ≠ 0} (isOpen_ne_fun hq.continuous continuous_const)
    (fun x => f x / q x) (fun x h => (hf x).div₀ (hq x) h) ε hε
  refine ⟨t,ht,fun x hx => ?_⟩
  by_cases h : ρ x = 0
  · rw [unchanged (hf x) (hρ x) h]
    exact hr x h (by simpa [h] using hx)
  exact regular_quotient (hf x) (hq x) (mul_ne_zero h h) hx reg

end Brunnian.Level
