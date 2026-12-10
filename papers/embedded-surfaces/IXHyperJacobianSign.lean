import IXHyperVolume
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Isometries have a constant Jacobian sign on the upper half-space. The square
of every isometry and every product of positive isometries preserve orientation. -/
noncomputable section
open Filter Set Topology Function
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.HyperJacobian
open private probe anchor coordinates from IXHyperDifferential

/-- Five distance measurements at a point determine its Euclidean coordinates smoothly. -/
theorem smooth_at (u : Upper ≃ₜ Upper)
    (hu : ∀ p q, coshDistance (u p) (u q)=coshDistance p q) (p : Upper) :
    ContDiffAt ℝ 1 (lift u) p.val := by
  let F := fun a b => probe (u.symm (anchor a b))
  let Z := fun x => F 1 0 x + F (-1) 0 x - 2 * F 0 0 x
  have hF (a b : ℝ) (x : Upper) : F a b x.val = coshDistance (u x) (anchor a b) := by
    change coshDistance x (u.symm _) = _
    rw [←hu, u.apply_symm_apply]
  have hz (x : Upper) : Z x.val = ((u x).val 2)⁻¹ := by
    dsimp only [Z]
    simpa only [hF] using (coordinates (u x)).1
  have dF (a b : ℝ) : ContDiffAt ℝ 1 (F a b) p.val := by
    change ContDiffAt ℝ 1 (fun x : Coordinates => 1+(∑ i,(x i-(u.symm (anchor a b)).val i)^2)/(2*x 2*(u.symm (anchor a b)).val 2)) p.val
    have nz : 2 * p.val 2 * (u.symm (anchor a b)).val 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) p.property.ne') (u.symm (anchor a b)).property.ne'
    fun_prop (disch := assumption)
  have dZ : ContDiffAt ℝ 1 Z p.val := (dF _ _ |>.add (dF _ _)).sub (contDiffAt_const.mul (dF _ _))
  have nz : Z p.val ≠ 0 := by rw [hz]; exact inv_ne_zero (u p).property.ne'
  have h0 (x : Upper) : (F (-1) 0 x.val - F 1 0 x.val)/(2*Z x.val) = (u x).val 0 := by
    simp only [hF,hz,(coordinates (u x)).2.1]
    field_simp [(u x).property.ne']
  have h1 (x : Upper) : (F 0 (-1) x.val - F 0 1 x.val)/(2*Z x.val) = (u x).val 1 := by
    simp only [hF,hz,(coordinates (u x)).2.2]
    field_simp [(u x).property.ne']
  have quot (a b c d : ℝ) : ContDiffAt ℝ 1 (fun x => (F a b x - F c d x)/(2*Z x)) p.val := by
    simp only [div_eq_mul_inv]
    exact ((dF a b).sub (dF c d)).mul ((contDiffAt_const.mul dZ).inv (mul_ne_zero (by norm_num) nz))
  apply contDiffAt_pi.mpr
  intro i
  have nh := open_half.mem_nhds (x:=p.val) p.property
  fin_cases i
  · apply (quot (-1) 0 1 0).congr_of_eventuallyEq
    filter_upwards [nh] with x hx
    exact (congrFun (lift_val u ⟨x,hx⟩) 0).trans (h0 ⟨x,hx⟩).symm
  · apply (quot 0 (-1) 0 1).congr_of_eventuallyEq
    filter_upwards [nh] with x hx
    exact (congrFun (lift_val u ⟨x,hx⟩) 1).trans (h1 ⟨x,hx⟩).symm
  · apply (dZ.inv nz).congr_of_eventuallyEq
    filter_upwards [nh] with x hx
    change lift u x 2=(Z x)⁻¹
    rw [show lift u x=(u ⟨x,hx⟩).val from lift_val u ⟨x,hx⟩,hz ⟨x,hx⟩,inv_inv]


private def signedDet (u : Upper ≃ₜ Upper) (p : Upper) : ℝ := (fderiv ℝ (lift u) p.val).det

private theorem cont_det (u : Upper ≃ₜ Upper)
    (hu : ∀ p q,coshDistance (u p) (u q)=coshDistance p q) : Continuous (signedDet u) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact ContinuousLinearMap.continuous_det.continuousAt.comp (((smooth_at u hu p).continuousAt_fderiv (by decide)).comp continuous_subtype_val.continuousAt)

private theorem composed (u v : Upper ≃ₜ Upper) (hu : ∀ p q,coshDistance (u p) (u q)=coshDistance p q)
    (hv : ∀ p q,coshDistance (v p) (v q)=coshDistance p q) (p : Upper) :
    signedDet (u*v) p=signedDet u (v p)*signedDet v p := by
  have eqn : lift (u*v) =ᶠ[𝓝 p.val] lift u ∘ lift v := by
    filter_upwards [open_half.mem_nhds (x:=p.val) p.property] with x hx
    let z : Upper := ⟨x,hx⟩
    change lift (u*v) z.val=lift u (lift v z.val)
    rw [lift_val,lift_val,lift_val]; rfl
  have d := (differentiable u hu (v p)).hasFDerivAt
  have v0 := (differentiable v hv p).hasFDerivAt
  have c := (show HasFDerivAt (lift u) _ (lift v p.val) from (lift_val v p).symm ▸ d).comp p.val v0
  unfold signedDet
  rw [eqn.fderiv_eq,c.fderiv]
  exact LinearMap.det_comp (fderiv ℝ (lift u) (lift v p.val)).toLinearMap (fderiv ℝ (lift v) p.val).toLinearMap |>.trans (by rw [lift_val])

private theorem positive_iff (u : Upper ≃ₜ Upper)
    (hu : ∀ p q,coshDistance (u p) (u q)=coshDistance p q) :
    IsPositive u ↔ ∀ p,0<signedDet u p := by
  constructor
  · intro h p
    obtain ⟨L,d,pos⟩:=h p
    change HasFDerivWithinAt (lift u) L half p.val at d
    unfold signedDet
    rw [(d.hasFDerivAt (open_half.mem_nhds p.property)).fderiv]
    exact pos
  · intro h p
    exact ⟨_,(differentiable u hu p).hasFDerivAt.hasFDerivWithinAt,h p⟩

theorem positive_mul (u v : Upper ≃ₜ Upper) (hu : ∀ p q,coshDistance (u p) (u q)=coshDistance p q)
    (hv : ∀ p q,coshDistance (v p) (v q)=coshDistance p q) (posu : IsPositive u) (posv : IsPositive v) : IsPositive (u*v) := by
  apply (positive_iff (u*v) (fun p q=>(hu (v p) (v q)).trans (hv p q))).2
  intro p
  rw [composed u v hu hv]
  exact mul_pos ((positive_iff u hu).1 posu _) ((positive_iff v hv).1 posv _)

theorem positive_square (u : Upper ≃ₜ Upper) (hu : ∀ p q,coshDistance (u p) (u q)=coshDistance p q) : IsPositive (u*u) := by
  letI:=upper_contractible
  have nz (p : Upper) : signedDet u p≠0 := by
    have e:=jacobian u hu p
    exact abs_ne_zero.mp (e ▸ (pow_pos (div_pos (u p).property p.property) 3).ne')
  have sign (p q : Upper) : 0<signedDet u p → 0<signedDet u q := by
    intro hp
    by_contra! hn
    obtain ⟨x,hx⟩:=(intermediate_value_univ q p (cont_det u hu)) (show (0:ℝ)∈Set.Icc _ _ from ⟨hn,hp.le⟩)
    exact nz x hx
  apply (positive_iff (u*u) (fun p q=>(hu (u p) (u q)).trans (hu p q))).2
  intro p
  rw [composed u u hu hu]
  rcases lt_or_gt_of_ne (nz p) with neg|pos
  · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt (fun x=>neg.not_gt (sign _ _ x))) (nz _)) neg
  · exact mul_pos (sign _ _ pos) pos
end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.HyperJacobian
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.HyperJacobian.positive_square
