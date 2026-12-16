module

public import Brunnian.Euclidean.Cylinder
public import Brunnian.Euclidean.Embedding

/-!
# Recovering the smooth structure on product tubes

In the cylinder comparison the product model carries Mathlib's type
tag for products. Removing the tag gives the self model with the same
charts, so the embedding test from Euclidean realizations applies.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Euclidean
open Appendix StandardSphere Function Set Filter Topology Manifold
open scoped Manifold ContDiff

theorem tube_embedding (p : Realization ((𝓡 2).prod 𝓘(ℝ,ℂ)) (S 2 × ℂ) (int4 cap)) (a : V → V) (f : S 2 × ℂ → S 4)
    (h : ∀ x, a (p.c x) = point (f x)) (ha : IsEmb a (int4 cap) (sphere 4)) :
    IsSmoothEmbedding ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ f := by
  let _ : Fact (Module.finrank ℝ (E 3) = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  let _ : Fact (Module.finrank ℝ (E 5) = 4+1) := ⟨finrank_euclideanSpace_fin⟩
  have hm : IsManifold ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ (S 2 × ℂ) := inferInstance
  let _ : ChartedSpace (E 2 × ℂ) (S 2 × ℂ) :=
    inferInstanceAs (ChartedSpace (ModelProd (E 2) ℂ) (S 2 × ℂ))
  have e : (𝓡 2).prod 𝓘(ℝ,ℂ) = 𝓘(ℝ,E 2 × ℂ) := by
    ext x <;> first | rfl | exact iff_of_true ⟨trivial,trivial⟩ trivial
  have _ : IsManifold 𝓘(ℝ,E 2 × ℂ) ∞ (S 2 × ℂ) := by
    rw [← e]
    exact hm
  revert p
  rw [e]
  intro p h
  exact (p.embedding_iff (Euclidean.round (by decide : 4 < 10)) h).mpr ha

end Brunnian.Euclidean
