module

public import Brunnian.Level.Model

/-!
# Differentials of the real and imaginary parts

Use the real tangent spaces throughout. Equality on a neighbourhood
preserves the differential into any real normed vector space.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Level
open Set Function Filter Topology Manifold Appendix
open scoped Manifold ContDiff

section Calculus

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F G : M → V} {x : M}

theorem derivative_congr (h : F =ᶠ[𝓝 x] G) :
    mvfderiv (𝓡 d) F x = mvfderiv (𝓡 d) G x := by
  unfold mvfderiv
  rw [h.mfderiv_eq]
  rfl

theorem linear_part (ℓ : V →L[ℝ] ℝ) (h : ContMDiffAt (𝓡 d) 𝓘(ℝ,V) ∞ F x)
    (v : TangentSpace (𝓡 d) x) :
    mvfderiv (𝓡 d) (fun p => ℓ (F p)) x v = ℓ (mvfderiv (𝓡 d) F x v) := by
  have hc : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ ℓ := ℓ.contDiff.contMDiff
  change mvfderiv (𝓡 d) (ℓ ∘ F) x v = _
  rw [mvfderiv_comp_apply x ((hc _).mdifferentiableAt (by simp))
    (h.mdifferentiableAt (by simp)), mvfderiv_eq_fderiv, ℓ.hasFDerivAt.fderiv]
  rfl

end Calculus

variable {d : ℕ} {F : S d → ℂ} {x : S d}

theorem smooth_re (h : ContMDiff (𝓡 d) 𝓘(ℝ,ℂ) ∞ F) :
    ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ (fun p => (F p).re) :=
  (Complex.reCLM.contDiff.contMDiff).comp h

theorem smooth_im (h : ContMDiff (𝓡 d) 𝓘(ℝ,ℂ) ∞ F) :
    ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ (fun p => (F p).im) :=
  (Complex.imCLM.contDiff.contMDiff).comp h

theorem transverse_of_rank (h : ContMDiffAt (𝓡 d) 𝓘(ℝ,ℂ) ∞ F x)
    (hr : Surjective (mvfderiv (𝓡 d) F x)) : TransverseAt F x := by
  refine ⟨h, fun _ r => ?_⟩
  obtain ⟨v,hv⟩ := hr ⟨0,r⟩
  exact ⟨v,(linear_part Complex.imCLM h v).trans (congrArg Complex.im hv)⟩

theorem transverse_congr {G : S d → ℂ} (h : TransverseAt F x) (he : G =ᶠ[𝓝 x] F) :
    TransverseAt G x := by
  refine ⟨h.1.congr_of_eventuallyEq he, fun hg => ?_⟩
  have hi : (fun p => (G p).im) =ᶠ[𝓝 x] fun p => (F p).im :=
    he.mono fun _ e => congrArg Complex.im e
  rw [derivative_congr hi]
  exact h.2 ((congrArg Complex.im he.eq_of_nhds).symm.trans hg)

end Brunnian.Level
