module

public import Formal.Inputs

@[expose] public section
noncomputable section
namespace Niu

open scoped Manifold ContDiff
local notation "JS" => 𝓘(ℝ,Strip)
local notation "JM" => 𝓘(ℝ,Euc4)

/-- Reverse the three normal coordinates, keeping the oriented axis. -/
def reverseNormal : Strip ≃L[ℝ] Strip :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)

theorem reverseNormal_apply (z : Strip) : reverseNormal z = (z.1,-z.2) := rfl

theorem reverseNormal_det : LinearMap.det reverseNormal.toLinearEquiv.toLinearMap = -1 := by
  have e : reverseNormal.toLinearEquiv.toLinearMap =
      LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
        ((-1 : ℝ) • (LinearMap.id : Euc3 →ₗ[ℝ] Euc3)) := by
    apply LinearMap.ext
    intro z
    change (z.1,-z.2) = (z.1,(-1 : ℝ) • z.2)
    simp
  rw [e,LinearMap.det_prodMap, LinearMap.det_smul]
  norm_num [Euc3]

theorem reverseNormal_local : IsLocalDiffeomorph JS JS ∞ reverseNormal :=
  reverseNormal.toDiffeomorph.isLocalDiffeomorph

theorem ref_exists : Nonempty (Euc4 ≃ₗ[ℝ] Strip) := by
  apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
  norm_num [Strip,Euc4,Euc3,Module.finrank_prod]

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M]

/-- Jacobian sign with respect to a tangent coordinate frame at the
axis origin. The reference identifies a positively oriented basis in
the chart with the standard basis of the product. -/
def jac (r : Euc4 ≃ₗ[ℝ] Strip) (f : Strip → M) : ℝ :=
  LinearMap.det (r.toLinearMap.comp (mfderiv JS JM f 0).toLinearMap)

theorem jac_nonzero (r : Euc4 ≃ₗ[ℝ] Strip) {f : Strip → M}
    (h : IsLocalDiffeomorphAt JS JM ∞ f 0) : jac r f ≠ 0 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let a : Strip ≃ₗ[ℝ] Euc4 := (h.mfderivToContinuousLinearEquiv hn).toLinearEquiv
  unfold jac
  rw [← h.mfderivToContinuousLinearEquiv_coe hn]
  exact (a.trans r).isUnit_det'.ne_zero

theorem jac_reverse (r : Euc4 ≃ₗ[ℝ] Strip) {f : Strip → M}
    (h : IsLocalDiffeomorphAt JS JM ∞ f 0) :
    jac r (f ∘ reverseNormal) = -jac r f := by
  have hf : MDifferentiableAt JS JM f (reverseNormal 0) := by
    rw [map_zero]
    exact h.mdifferentiableAt (by simp)
  have ha := (reverseNormal_local 0).mdifferentiableAt (by simp)
  have hd : fderiv ℝ (⇑reverseNormal) 0 = reverseNormal.toContinuousLinearMap :=
    reverseNormal.toContinuousLinearMap.hasFDerivAt.fderiv
  let H (z : Strip) : Strip →ₗ[ℝ] Strip :=
    r.toLinearMap.comp (mfderiv JS JM f z).toLinearMap
  let J : Strip →ₗ[ℝ] Strip := (mfderiv JS JS reverseNormal 0).toLinearMap
  have he : J = reverseNormal.toLinearEquiv.toLinearMap := by
    unfold J
    rw [mfderiv_eq_fderiv,hd]
    rfl
  unfold jac
  rw [mfderiv_comp 0 hf ha]
  change LinearMap.det ((H (reverseNormal 0)).comp J) = - LinearMap.det (H 0)
  rw [map_zero,he,LinearMap.det_comp,reverseNormal_det,mul_neg_one]

variable {G X : Type} [Group G] [MetricSpace X]
  {d : Deck G M X} {g : G} {c : ℝ → X} {N : Strip → X}

theorem NormalMap.reverse (h : NormalMap d g c N) : NormalMap d g c (N ∘ reverseNormal) where
  cont := h.cont.comp reverseNormal.continuous
  center t := by simp [reverseNormal_apply,h.center]
  periodic n z := h.periodic n (reverseNormal z)
  rays := by
    obtain ⟨ε,he,H⟩ := h.rays
    refine ⟨ε,he,fun t v r s => ?_⟩
    simpa only [Function.comp_apply,reverseNormal_apply,smul_neg,norm_neg] using H t (-v) r s
  normal z s := h.normal (reverseNormal z) s
  local_frame t := by
    have e : reverseNormal (t,0) = (t,0) := by simp [reverseNormal_apply]
    apply (reverseNormal_local (t,0)).comp JM M (g := d.p ∘ N)
    rw [e]
    exact h.local_frame t
  small w w' e := by
    let R : W → W := fun y => (y.1,⟨-y.2.val, by
      rw [Metric.mem_closedBall,dist_zero_right,norm_neg]
      exact disk_le y.2⟩)
    have he := h.small (R w) (R w') e
    have e₁ : (w.1 : Circle1) = (w'.1 : Circle1) := congrArg Prod.fst he
    have e₂ : -w.2.val = -w'.2.val := congrArg (fun v : V => v.2.val) he
    exact Prod.ext e₁ (Subtype.ext (neg_injective e₂))

/-- This works for either local orientation at the chosen base point. -/
theorem NormalMap.with_sign (h : NormalMap d g c N) (r : Euc4 ≃ₗ[ℝ] Strip) :
    ∃ P, NormalMap d g c P ∧ 0 < jac r (d.p ∘ P) ∧ (P = N ∨ P = N ∘ reverseNormal) := by
  have h₀ : IsLocalDiffeomorphAt JS JM ∞ (d.p ∘ N) 0 := h.local_frame 0
  rcases lt_or_gt_of_ne (jac_nonzero r h₀) with H|H
  · exact ⟨_,h.reverse,(jac_reverse r h₀).trans_gt (neg_pos.mpr H),Or.inr rfl⟩
  · exact ⟨_,h,H,Or.inl rfl⟩

end Niu
