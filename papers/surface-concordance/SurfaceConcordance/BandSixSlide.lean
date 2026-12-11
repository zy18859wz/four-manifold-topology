import SurfaceConcordance.BandSixFamily

/-! The elementary two-coordinate slide using the smooth cutoff and the
inverse function theorem. A finite composition handles the larger offsets. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]

open scoped NNReal
abbrev planar := Diffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞

def square : Set Plane := Icc (-2:ℝ) 2 ×ˢ Icc (-2:ℝ) 2

def brush (x : Plane) : Plane := (cutoff x.1 * cutoff x.2,0)

theorem brush_smooth : ContDiff ℝ ∞ brush :=
  ((cutoff_smooth.comp contDiff_fst).mul (cutoff_smooth.comp contDiff_snd)).prodMk contDiff_const

theorem brush_off (x : Plane) (hx : x ∉ square) : brush x = 0 := by
  by_cases p : 2 ≤ |x.1|
  · simp [brush,cutoff_supported p]
  have q : 2 ≤ |x.2| := by
    by_contra! q
    exact hx ⟨Ioo_subset_Icc_self (abs_lt.mp (lt_of_not_ge p)),Ioo_subset_Icc_self (abs_lt.mp q)⟩
  simp [brush,cutoff_supported q]

theorem brush_bound : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 δ, ∀ x : Plane,
    ‖fderiv ℝ (t • brush) x‖ ≤ 1/2 := by
  have comp : HasCompactSupport brush :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
      (fun x h => by_contra (fun k => h (brush_off x k)))
  obtain ⟨K,pos,b⟩ := comp.exists_bound_iteratedFDeriv brush_smooth 1
  refine ⟨(1/2)/(K+1),by positivity,?_⟩
  intro t ht x
  rw [fderiv_const_smul (brush_smooth.differentiable (by simp) x),norm_smul,Real.norm_of_nonneg ht.1]
  calc
    _ ≤ t*K := mul_le_mul_of_nonneg_left (by simpa only [norm_iteratedFDeriv_one] using b 1 le_rfl x) ht.1
    _ ≤ t*(K+1) := by linarith [ht.1]
    _ ≤ _ := (le_div_iff₀ (by linarith : 0 < K+1)).mp ht.2

theorem perturb {g : Plane → Plane} (sm : ContDiff ℝ ∞ g)
    (b : ∀ x, ‖fderiv ℝ g x‖ ≤ 1/2) :
    ∃ e : planar, ∀ x, e x = x + g x := by
  let f := (id : Plane → Plane) + g
  let L := ContinuousLinearEquiv.refl ℝ Plane
  have si : ContDiff ℝ ∞ f := contDiff_id.add sm
  have lip : LipschitzWith (1/2 : ℝ≥0) g := by
    apply lipschitzWith_of_nnnorm_fderiv_le (sm.differentiable (by simp))
    intro x
    exact_mod_cast b x
  have ap : ApproximatesLinearOn f (L : Plane →L[ℝ] Plane) univ (1/2) := by
    apply ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith.mpr
    have eq : (fun x => f x - L x) = g := by funext x; simp [f,L]
    change LipschitzOnWith _ (fun x => f x - L x) univ
    rw [eq]
    exact lip.lipschitzOnWith
  have strict : (1/2 : ℝ≥0) < ‖(L.symm : Plane →L[ℝ] Plane)‖₊⁻¹ := by
    change (1/2 : ℝ≥0) < ‖(ContinuousLinearMap.id ℝ Plane)‖₊⁻¹
    norm_num
  let e := ap.toHomeomorph f (.inr strict)
  have inv : ContDiff ℝ ∞ e.symm := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    let y := e.symm x
    let D := fderiv ℝ g y
    let A := (ContinuousLinearMap.id ℝ Plane) + D
    have inj : Function.Injective A := by
      refine (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_ : A.toLinearMap.ker = ⊥))
      intro w hw
      change w + D w = 0 at hw
      have a := D.le_opNorm w
      rw [show D w = -w by exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hw),norm_neg] at a
      exact norm_eq_zero.mp (le_antisymm (by nlinarith [show ‖D‖ ≤ 1/2 from b y,norm_nonneg w]) (norm_nonneg _))
    let E := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr inj)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj))
    have der : HasFDerivAt f (E : Plane →L[ℝ] Plane) y :=
      (hasFDerivAt_id _).add (sm.differentiable (by simp) y).hasFDerivAt
    exact e.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ x) der si.contDiffAt
  exact ⟨⟨e.toEquiv,si.contMDiff,inv.contMDiff⟩,fun _ => rfl⟩

theorem slide (c : ℝ) (hc : c ∈ Icc 0 (1/4:ℝ)) :
    ∃ e : planar, (∀ p ∉ square, e p = p) ∧ (∀ p, (e p).2 = p.2) ∧ e 0 = (c,0) := by
  obtain ⟨δ,hδ,b⟩ := brush_bound
  obtain ⟨m,hm⟩ := exists_nat_gt (c/δ)
  have pos : 0 < (m:ℝ) := lt_of_le_of_lt (div_nonneg hc.1 hδ.le) hm
  let t := c / m
  have ht : t ∈ Icc 0 δ := ⟨div_nonneg hc.1 pos.le,(div_le_iff₀ pos).mpr
    (by rw [mul_comm]; exact ((div_lt_iff₀ hδ).mp hm).le)⟩
  obtain ⟨d,hd⟩ := perturb (brush_smooth.const_smul t) (b t ht)
  have calc_step (k : ℕ) (hk : k ≤ m) : ∃ e : planar,
      (∀ p ∉ square, e p = p) ∧ (∀ p, (e p).2 = p.2) ∧ e 0 = (k*t,0) := by
    induction k with
    | zero =>
      refine ⟨Diffeomorph.refl _ _ _,fun _ _ => rfl,fun _ => rfl,?_⟩
      simp
      rfl
    | succ k ih =>
      obtain ⟨e,fix,snd,hit⟩ := ih (Nat.le_of_succ_le hk)
      refine ⟨e.trans d,?_,?_,?_⟩
      · intro p hp
        change d (e p) = p
        rw [fix p hp,hd,brush_off _ hp,smul_zero,add_zero]
      · intro p
        change (d (e p)).2 = p.2
        simp [hd,brush,snd]
      · change d (e 0) = _
        have k' : (k:ℝ) ≤ m := by exact_mod_cast Nat.le_of_succ_le hk
        have m' : m*t = c := mul_div_cancel₀ _ pos.ne'
        have w : (k:ℝ)*t ∈ Icc (-1:ℝ) 1 := ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) ht.1],
          by linarith [mul_le_mul_of_nonneg_right k' ht.1,hc.2]⟩
        rw [hit,hd]
        ext <;> simp [brush,cutoff_flat _ w,cutoff_at_zero] <;> ring
  simpa only [show m*t = c from mul_div_cancel₀ _ pos.ne'] using calc_step m le_rfl

end SurfaceConcordance.GraphBuild.Separation


