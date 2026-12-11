import SurfaceConcordance.EightIntrinsicSide

/-! The collar coordinates have the boundary direction first, the
surface direction second, and the negative inward direction last. -/
noncomputable section
namespace SurfaceConcordance.Band.Intrinsic
open Geometric Set Topology Manifold Filter
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Triple := ℝ × Plane

theorem rank_normal {x : Plane} (hx : x ∈ domain)
    (q : Plane → Triple) (sm : DifferentiableAt ℝ q x)
    (rank : Function.Injective (fderiv ℝ q x))
    (vanish : ∀ᶠ y in 𝓝[domain] x, (q y).2.1 = 0) :
    fderiv ℝ (fun y => (q y).2.2) x ≠ 0 := by
  have unique : UniqueDiffOn ℝ domain :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 1))
  have z : fderiv ℝ (fun y => (q y).2.1) x = 0 := by
    have e : (fun y => (q y).2.1) =ᶠ[𝓝[domain] x] (fun _ => 0) := vanish
    have a := e.fderivWithin_eq_of_mem (𝕜:=ℝ) hx
    rw [sm.snd.fst.fderivWithin (unique _ hx),
      (differentiableAt_const (0:ℝ)).fderivWithin (unique _ hx),fderiv_const_apply] at a
    exact a
  intro e
  rw [sm.hasFDerivAt.snd.fst.fderiv] at z
  rw [sm.hasFDerivAt.snd.snd.fderiv] at e
  have inj : Function.Injective (fderiv ℝ (fun y => (q y).1) x).toLinearMap := by
    rw [sm.hasFDerivAt.fst.fderiv]
    intro a b hab
    exact rank (Prod.ext hab (Prod.ext
      ((DFunLike.congr_fun z a).trans (DFunLike.congr_fun z b).symm)
      ((DFunLike.congr_fun e a).trans (DFunLike.congr_fun e b).symm)))
  have bad := LinearMap.finrank_le_finrank_of_injective inj
  rw [plane_dim,Module.finrank_self] at bad
  omega

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M]

/-- The two set equalities of condition (3) in an ordinary local
coordinate patch. The last coordinate points *out* of the band. -/
def CollarAt (T K : Set M) (p : M) : Prop :=
  ∃ (u : Triple → M) (z : Triple),
    IsLocalDiffeomorph 𝓘(ℝ,Triple) (𝓡 3) ∞ u ∧ Function.Injective u ∧ u z = p ∧
    (∀ w, u w ∈ T ↔ w.2.2 = 0) ∧ (∀ w, u w ∈ K ↔ w.2.1 = 0 ∧ w.2.2 ≤ 0)

theorem inverse_at {E F H H' A D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E H} {L : ModelWithCorners ℝ F H'}
    [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace D] [ChartedSpace H' D]
    [Nonempty A] {u : A → D} (h : IsLocalDiffeomorph J L ∞ u) (inj : Function.Injective u) (y : A) :
    ContMDiffAt L J ∞ (Function.invFun u) (u y) := by
  have a := h y
  have eq : Function.invFun u =ᶠ[𝓝 (u y)] a.localInverse := by
    filter_upwards [a.localInverse_eventuallyEq_right] with z hz
    exact (congrArg (Function.invFun u) hz.symm).trans (Function.leftInverse_invFun inj _)
  exact a.contMDiffAt_localInverse.congr_of_eventuallyEq eq

theorem product {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc 4) X] [Nonempty M]
    (e : C(M × ℝ,X)) (h : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ,ℝ)) (𝓡 4) ∞ e)
    (inj : Function.Injective e) : Nonempty (Product e) := by
  let p := Function.invFun (e : M × ℝ → X)
  exact ⟨⟨IsOpenEmbedding.of_continuous_injective_isOpenMap e.continuous inj h.isOpenMap,
    h.contMDiff,Prod.fst ∘ p,Prod.snd ∘ p,Function.leftInverse_invFun inj,
    fun y => (inverse_at h inj y).fst,fun y => (inverse_at h inj y).snd⟩⟩

end SurfaceConcordance.Band.Intrinsic
