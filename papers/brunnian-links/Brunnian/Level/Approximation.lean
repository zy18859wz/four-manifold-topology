module

public import Brunnian.Level.Calculus

/-!
# Uniform control of zeros and disjointness

The complement of a fixed open neighbourhood of the zero set is
compact. Its positive lower bound for the norm controls new zeros.
An independent uniform bound keeps the left half-plane away from
points where the original function had value 1.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Level
open Set Function Filter Topology Manifold Appendix
open scoped Manifold ContDiff

variable {d : ℕ}

/-- Control of the original zero germ and the entire perturbed ray. -/
structure Prepared (F : C(S d,ℂ)) (G : S d → ℂ) : Prop where
  transverse : ∀ x, TransverseAt G x
  small : ∀ x, dist (G x) (F x) < 1/2
  agrees : ∀ x, F x = 0 → G =ᶠ[𝓝 x] F
  zero : ∀ x, G x = 0 ↔ F x = 0
  rank : ∀ x, G x = 0 → Surjective (mvfderiv (𝓡 d) G x)

theorem Prepared.away {F : C(S d,ℂ)} {G : S d → ℂ} (h : Prepared F G)
    {x : S d} (hx : (G x).re ≤ 0) : F x ≠ 1 := by
  intro he
  have hdist := h.small x
  rw [he,dist_eq_norm] at hdist
  have ha := (Complex.abs_re_le_norm (G x - 1)).trans_lt hdist
  rw [Complex.sub_re,Complex.one_re,abs_lt] at ha
  linarith

theorem prepare (approx : RelativeTransversality) (F : C(S d,ℂ))
    (hs : ∀ x, F x = 0 → ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 d) 𝓘(ℝ,ℂ) ∞ F y ∧
      Surjective (mvfderiv (𝓡 d) F y)) :
    ∃ G : S d → ℂ, Prepared F G := by
  let U := interior {y | ContMDiffAt (𝓡 d) 𝓘(ℝ,ℂ) ∞ F y ∧ Surjective (mvfderiv (𝓡 d) F y)}
  have hu : {x | F x = 0} ⊆ U :=
    fun x h => mem_interior_iff_mem_nhds.mpr (hs x h)
  obtain ⟨V,hV,h0,hcl⟩ := normal_exists_closure_subset
    (isClosed_eq F.continuous continuous_const) isOpen_interior hu
  have hreg (x : S d) (hx : x ∈ closure V) : ∀ᶠ y in 𝓝 x, TransverseAt F y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp (hcl hx)] with y hy
    exact transverse_of_rank hy.1 hy.2
  have hpos : ∀ x ∈ Vᶜ, 0 < ‖F x‖ := by
    intro x hx
    exact norm_pos_iff.mpr (fun h => hx (h0 h))
  obtain ⟨δ,hδ,hbound⟩ :=
    hV.isClosed_compl.isCompact.exists_forall_le' F.continuous.norm.continuousOn hpos
  obtain ⟨G,ht,hd,he⟩ := approx F (closure V) isClosed_closure.isCompact hreg (min (1/2) δ)
    (lt_min (by norm_num) hδ)
  have agree (x : S d) (hx : F x = 0) : G =ᶠ[𝓝 x] F := he x (subset_closure (h0 hx))
  have zero (x : S d) : G x = 0 ↔ F x = 0 := by
    by_cases hx : x ∈ closure V
    · rw [(he x hx).eq_of_nhds]
    have hne : x ∈ Vᶜ := fun h => hx (subset_closure h)
    constructor
    · intro e
      have h := (hd x).trans_le (min_le_right _ _)
      rw [e,dist_zero_left] at h
      exact (h.not_ge (hbound x hne)).elim
    exact fun e => ((agree x e).eq_of_nhds).trans e
  refine ⟨G,ht,fun x => (hd x).trans_le (min_le_left _ _),agree,zero,?_⟩
  intro x hx
  have e := (zero x).mp hx
  rw [derivative_congr (agree x e)]
  exact (hs x e).self_of_nhds.2

end Brunnian.Level
