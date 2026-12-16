module

public import Brunnian.Level.Calculus

/-!
# Testing the regularity of a cut on an embedded manifold

A smooth ambient curve lying locally in the embedding image lifts
smoothly. A nonzero scalar derivative on this curve therefore detects
surjectivity on the embedded manifold.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube
open Set Function Topology Filter Appendix Manifold
open scoped Manifold ContDiff

variable {d k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    {r : ℝ}

theorem rank_along {b : M → ℝ} (hb : ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ b)
    (hr : 0 < r) {ψ : ℝ → M} (hψ : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 d) ∞ ψ r)
    (e : b ∘ ψ =ᶠ[𝓝 r] fun t => r^2 - t^2) :
    Surjective (mvfderiv (𝓡 d) b (ψ r)) := by
  have der : HasDerivAt (fun t : ℝ => r^2 - t^2) (-(r+r)) r := by
    have d := (hasDerivAt_const r (r*r)).sub ((hasDerivAt_id' r).mul (hasDerivAt_id' r))
    simp only [one_mul,mul_one,zero_sub] at d
    simp only [sq]
    exact d
  intro y
  let v := (NormedSpace.fromTangentSpace (𝕜 := ℝ) r).symm (y / (-(r+r)))
  refine ⟨mfderiv 𝓘(ℝ,ℝ) (𝓡 d) ψ r v,?_⟩
  have h := mvfderiv_comp_apply r ((hb _).mdifferentiableAt (by simp))
    (hψ.mdifferentiableAt (by simp)) v
  rw [← h,mvfderiv_eq_fderiv,e.fderiv_eq,der.hasFDerivAt.fderiv]
  have ne : -(r+r) ≠ 0 := neg_ne_zero.mpr (add_pos hr hr).ne'
  change y / (-(r+r)) * (-(r+r)) = y
  exact div_mul_cancel₀ y ne

theorem rank_curve {b : S k → ℝ} (hb : ContMDiff (𝓡 k) 𝓘(ℝ,ℝ) ∞ b)
    {f : M → S k} (hf : IsSmoothEmbedding (𝓡 d) (𝓡 k) ∞ f)
    (hr : 0 < r) {φ : ℝ → S k} (hφ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 k) ∞ φ)
    {x : M} (a : φ r = f x) (p : ∀ᶠ t in 𝓝 r, φ t ∈ range f)
    (e : b ∘ φ =ᶠ[𝓝 r] fun t => r^2 - t^2) :
    Surjective (mvfderiv (𝓡 d) (b ∘ f) x) := by
  let _ : Nonempty M := ⟨x⟩
  let ψ := invFun f ∘ φ
  have c : ψ r = x := by
    rw [show ψ r = invFun f (φ r) from rfl,a]
    exact leftInverse_invFun hf.isEmbedding.injective _
  have s : f ∘ ψ =ᶠ[𝓝 r] φ := p.mono fun _ h => invFun_eq h
  have u : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 d) ∞ ψ r := by
    apply (ContMDiffAt.iff_comp_isImmersionAt (hf.isImmersion.isImmersionAt _)).mpr
    have k := (hφ r).congr_of_eventuallyEq s
    exact ⟨hf.isEmbedding.isInducing.continuousAt_iff.mpr k.continuousAt,k⟩
  have z : (b ∘ f) ∘ ψ =ᶠ[𝓝 r] fun t => r^2 - t^2 := (s.fun_comp b).trans e
  exact c ▸ rank_along (hb.comp hf.contMDiff) hr u z

end Brunnian.AppendixTube
