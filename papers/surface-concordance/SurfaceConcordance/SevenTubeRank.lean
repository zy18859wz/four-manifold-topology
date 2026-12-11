import SurfaceConcordance.SevenTubeProfile
import SurfaceConcordance.MoveTubeInput

/-! Smoothness and rank in local charts. -/
noncomputable section
namespace SurfaceConcordance.Handle
open Set Topology Manifold Filter Geometric
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {E F G M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [ChartedSpace E M] [ChartedSpace F N] [ChartedSpace G P]
  {f : M → N} {g : N → P} {x : M}

structure FullAt (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace F N]
    (u : M → N) (z : M) : Prop where
  smooth : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ u z
  rank : Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) u z)

theorem FullAt.comp (hg : FullAt F G g (f x)) (hf : FullAt E F f x) : FullAt E G (g ∘ f) x := by
  refine ⟨hg.smooth.comp x hf.smooth,?_⟩
  rw [mfderiv_comp x (hg.smooth.mdifferentiableAt (by simp)) (hf.smooth.mdifferentiableAt (by simp))]
  exact hg.rank.comp hf.rank

theorem FullAt.congr {f' : M → N} (hf : FullAt E F f x) (e : f' =ᶠ[𝓝 x] f) :
    FullAt E F f' x := by
  refine ⟨hf.smooth.congr_of_eventuallyEq e,?_⟩
  rw [e.mfderiv_eq (I:=𝓘(ℝ,E)) (I':=𝓘(ℝ,F))]
  exact (tangentSpaceCast 𝓘(ℝ,F) (f x) (f' x)).injective.comp hf.rank

theorem FullAt.left (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f x)
    (k : N → M) (hk : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ k (f x))
    (eq : k ∘ f =ᶠ[𝓝 x] id) : FullAt E F f x := by
  refine ⟨hf,?_⟩
  have d := mfderiv_comp x (hk.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [eq.mfderiv_eq (I:=𝓘(ℝ,E)) (I':=𝓘(ℝ,E)),mfderiv_id] at d
  intro v w h
  have c := congrArg (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) k (f x)) h
  rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,← d] at c
  exact c

theorem FullAt.embedding (hf : IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (z : M) :
    FullAt E F f z := ⟨hf.contMDiff _,hf.isImmersion.mfderiv_injective (by simp) _⟩
end

theorem neck_full {x : V} (h : x ≠ 0) : FullAt V Box neck x := by
  obtain ⟨k,hk,eq⟩ := neck_leftInverse h
  exact FullAt.left (neck_smooth h).contMDiffAt k hk.contMDiffAt eq

theorem regular_full {W : Type*} [TopologicalSpace W] [ChartedSpace (Euc 4) W]
    {P : Box → W} {z : Box} (h : Band.RegularAt 4 P z) : FullAt Box (Euc 4) P z := by
  obtain ⟨k,hk,_,_,eq⟩ := h.inverse
  exact FullAt.left h.smooth k hk eq

end SurfaceConcordance.Handle
