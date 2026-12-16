module

public import Brunnian.StandardDisk.Parameter
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# A test for transversality to the unit sphere

A smooth curve on which a boundary defining function grows linearly
has nonzero radial derivative at the boundary. Otherwise normalizing
the curve would preserve its derivative and force that linear term
to vanish.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Appendix Set Function Topology Filter
open scoped ContDiff

variable {n m : ℕ} {f : E n → E m} {x : E n} {c : ℝ}

/-- The derivative of the radial coordinate is nonzero at every
boundary point of the source disk. -/
def Transverse (f : E n → E m) : Prop :=
  ∀ x ∈ Metric.sphere (0 : E n) 1, fderiv ℝ (fun y => ‖f y‖) x ≠ 0

theorem linear_right {p : ℝ → ℝ} (h : HasDerivAt p 0 0)
    (he : ∀ᶠ t in 𝓝[≥] (0 : ℝ), p t = c * t) : c = 0 := by
  have q : HasDerivAt (fun t : ℝ => c * t) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have he' : p =ᶠ[𝓝[≥] (0 : ℝ)] (fun t => c * t) := he
  have d := q.hasDerivWithinAt.congr_of_eventuallyEq he' (he'.eq_of_nhdsWithin self_mem_Ici)
  exact (d.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0))

theorem radial_curve {γ : ℝ → E m} {v : E m} {φ : E m → ℝ}
    (h : HasDerivAt γ v 0) (hx : ‖γ 0‖ = 1)
    (hφ : DifferentiableAt ℝ φ (γ 0)) (hz : ∀ y, ‖y‖ = 1 → φ y = 0)
    (hd : HasDerivAt (fun t => ‖γ t‖) 0 0) : HasDerivAt (φ ∘ γ) 0 0 := by
  let β : ℝ → E m := fun t => ‖γ t‖⁻¹ • γ t
  have nz : ‖γ 0‖ ≠ 0 := by rw [hx]; exact one_ne_zero
  have d : HasDerivAt β v 0 := by
    have a := (hd.inv nz).smul h
    simpa only [β,Pi.smul_def,Pi.inv_def,hx,inv_one,one_smul,neg_zero,
      zero_div,zero_smul,add_zero] using! a
  have e : γ 0 = β 0 := by simp [β,hx]
  have z : φ ∘ β =ᶠ[𝓝 0] (fun _ => 0) := by
    have hn : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ≠ 0 :=
      h.continuousAt.eventually_ne (norm_ne_zero_iff.mp nz)
    filter_upwards [hn] with t ht
    exact hz _ (NormedSpace.norm_normalize ht)
  have db := hφ.hasFDerivAt.comp_hasDerivAt_of_eq 0 d e
  have zero := db.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq z)
  have dγ := hφ.hasFDerivAt.comp_hasDerivAt 0 h
  rw [zero] at dγ
  exact dγ

/-- A single smooth path of source parameters suffices, and the
height equality is needed only on the inward side. -/
theorem transverse_of_curve {u : ℝ → E n} {φ : E m → ℝ}
    (hf : DifferentiableAt ℝ f x) (hx : ‖f x‖ = 1)
    (hφ : DifferentiableAt ℝ φ (f x)) (hz : ∀ y, ‖y‖ = 1 → φ y = 0)
    (hu : DifferentiableAt ℝ u 0) (h0 : u 0 = x) (hc : c ≠ 0)
    (he : ∀ᶠ t in 𝓝[≥] (0 : ℝ), φ (f (u t)) = c * t) :
    fderiv ℝ (fun y => ‖f y‖) x ≠ 0 := by
  subst x
  intro eq
  have nz : f (u 0) ≠ 0 := norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)
  have hnorm := (hf.norm ℝ nz).hasFDerivAt.comp_hasDerivAt 0 hu.hasDerivAt
  rw [eq] at hnorm
  have h := radial_curve (hf.hasFDerivAt.comp_hasDerivAt 0 hu.hasDerivAt) hx hφ hz hnorm
  exact hc (linear_right h he)

end Brunnian.StandardDisk
