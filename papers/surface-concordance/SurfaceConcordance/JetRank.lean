import SurfaceConcordance.JetInputs
import SurfaceConcordance.PrescribedHomotopy

/-! Rank and configuration exclusions for a simultaneous perturbation. -/
noncomputable section
namespace SurfaceConcordance.Jet
open Geometric Manifold Set Topology
open scoped Manifold ContDiff
section Graph
variable {E F H K M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ E H} {K' : ModelWithCorners ℝ F K}

theorem graph_injective {b : M × I → N} (sm : ContMDiff (J.prod (𝓡∂ 1)) K' ∞ b)
    (z : M × I) (inj : Function.Injective (mfderiv J K' (fun x => b (x,z.2)) z.1)) :
    Function.Injective (mfderiv (J.prod (𝓡∂ 1)) (K'.prod (𝓡∂ 1)) (graph b) z) := by
  have md := sm.mdifferentiable (by simp) z
  unfold graph
  rw [mfderiv_prodMk md mdifferentiableAt_snd,mfderiv_snd]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v,t⟩ eq
  have ht : t = 0 := congrArg Prod.snd eq
  subst t
  have d := mfderiv_comp_apply z.1 (g:=b) (f:=fun x => (x,z.2)) md
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const) v
  rw [mfderiv_prod_left] at d
  refine Prod.ext (inj ?_) rfl
  change mfderiv J K' (fun x => b (x,z.2)) z.1 v = mfderiv J K' (fun x => b (x,z.2)) z.1 0
  rw [map_zero]
  have e := congrArg Prod.fst eq
  exact d.trans e

end Graph

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] {C : Set I}
    {b : S × I → X × ℝ}

theorem free_injective (full : RegularOff (𝓡 2) raisedModel C b) (z : S × I) (hz : z.2 ∉ C) :
    Function.Injective (mfderiv (𝓡 2) raisedModel (fun x => b (x,z.2)) z.1) := by
  have codim := full.1 z hz
  simp only [raisedModel,Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin] at codim
  let L := (mfderiv (𝓡 2) raisedModel (fun x => b (x,z.2)) z.1).toLinearMap
  change Function.Injective L
  rw [← LinearMap.ker_eq_bot]
  by_contra bad
  have d := L.finrank_range_add_finrank_ker
  have k := Submodule.one_le_finrank_iff.mpr bad
  change verticalRank (𝓡 2) raisedModel b z + Module.finrank ℝ (LinearMap.ker L) =
    Module.finrank ℝ (Euc 2) at d
  rw [finrank_euclideanSpace_fin] at d
  have small : verticalRank (𝓡 2) raisedModel b z ≤ 1 := by omega
  rcases (show verticalRank (𝓡 2) raisedModel b z = 0 ∨ verticalRank (𝓡 2) raisedModel b z = 1 by omega) with e|e <;> norm_num [e] at codim

theorem frozen_injective {z : S × I}
    (sm : ContMDiff (cyl 2) raisedModel ∞ b)
    (emb : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun x : S => (b (x,z.2)).1)) :
    Function.Injective (mfderiv (𝓡 2) raisedModel (fun x => b (x,z.2)) z.1) := by
  have m : ContMDiff (𝓡 2) raisedModel ∞ (fun x => b (x,z.2)) :=
    sm.comp (contMDiff_id.prodMk contMDiff_const)
  intro u v h
  apply emb.isImmersion.mfderiv_injective (by simp) z.1
  change mfderiv (𝓡 2) (𝓡 4) (Prod.fst ∘ fun x => b (x,z.2)) z.1 u =
    mfderiv (𝓡 2) (𝓡 4) (Prod.fst ∘ fun x => b (x,z.2)) z.1 v
  rw [mfderiv_comp_apply z.1 mdifferentiableAt_fst (m.mdifferentiable (by simp) _),
    mfderiv_comp_apply z.1 mdifferentiableAt_fst (m.mdifferentiable (by simp) _),h]

theorem coincidence_free
    (fixed : ∀ t ∈ C, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun x : S => (b (x,t)).1))
    {u v : S × I} (ne : u ≠ v) (eq : graph (Prod.fst ∘ b) u = graph (Prod.fst ∘ b) v) :
    u.2 ∉ C := by
  intro h
  have time := congrArg Prod.snd eq
  change u.2 = v.2 at time
  apply ne
  refine Prod.ext ((fixed _ h).isEmbedding.injective ?_) time
  conv_rhs => rw [time]
  have e := congrArg Prod.fst eq
  exact e

theorem no_triple (small : RegularOff (𝓡 2) (𝓡 4) C (Prod.fst ∘ b))
    (fixed : ∀ t ∈ C, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun x : S => (b (x,t)).1))
    (u v w : S × I) (eq : graph (Prod.fst ∘ b) u = graph (Prod.fst ∘ b) v)
    (eq' : graph (Prod.fst ∘ b) u = graph (Prod.fst ∘ b) w) :
    u = v ∨ u = w ∨ v = w := by
  by_contra! h
  have codim := small.2.2 u v w (coincidence_free fixed h.1 eq) h.1 h.2.1 h.2.2 eq eq'
  norm_num [Euc] at codim

end SurfaceConcordance.Jet
