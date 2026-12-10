import VIIIHyperbolicGeometry
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Smoothness and the unsigned Jacobian from the upper-half-space distance formula. -/
noncomputable section
open Function Set Filter Topology MeasureTheory
open scoped Matrix ENNReal
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian

set_option backward.isDefEq.respectTransparency false
namespace HyperJacobian

def half : Set Coordinates := {x | 0 < x 2}

theorem open_half : IsOpen half := isOpen_lt continuous_const (continuous_apply 2)

def lift (u : Upper ≃ₜ Upper) (x : Coordinates) : Coordinates :=
  if h : 0<x 2 then (u ⟨x,h⟩).val else 0

@[simp] theorem lift_val (u : Upper ≃ₜ Upper) (x : Upper) : lift u x.val=(u x).val := dite_eq_left x.property

private def anchor (x y : ℝ) : Upper := ⟨![x,y,1],by simp⟩

private def probe (p : Upper) (x : Coordinates) : ℝ :=
  1+(∑ i,(x i-p.val i)^2)/(2*x 2*p.val 2)

private theorem probe_diff (p : Upper) (x : Upper) : DifferentiableAt ℝ (probe p) x.val := by
  unfold probe
  have nz : 2 * x.val 2 * p.val 2 ≠ 0 := by have := x.property; have := p.property; positivity
  fun_prop (disch := assumption)

private theorem coordinates (p : Upper) :
    coshDistance p (anchor 1 0) + coshDistance p (anchor (-1) 0) - 2*coshDistance p (anchor 0 0) = (p.val 2)⁻¹ ∧
    coshDistance p (anchor (-1) 0) - coshDistance p (anchor 1 0) = 2*p.val 0/(p.val 2) ∧
    coshDistance p (anchor 0 (-1)) - coshDistance p (anchor 0 1) = 2*p.val 1/(p.val 2) := by
  have an (a b : ℝ) : (anchor a b).val 2 = 1 := rfl
  have ax (a b : ℝ) : (anchor a b).val 0 = a := rfl
  have ay (a b : ℝ) : (anchor a b).val 1 = b := rfl
  simp only [coshDistance,Fin.sum_univ_three,an,ax,ay]
  have nz:=p.property.ne'
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

/-- Five distance measurements at a point determine its Euclidean coordinates smoothly. -/
theorem differentiable (u : Upper ≃ₜ Upper)
    (hu : ∀ p q, coshDistance (u p) (u q)=coshDistance p q) (p : Upper) :
    DifferentiableAt ℝ (lift u) p.val := by
  let F := fun a b => probe (u.symm (anchor a b))
  let Z := fun x => F 1 0 x + F (-1) 0 x - 2 * F 0 0 x
  have hF (a b : ℝ) (x : Upper) : F a b x.val = coshDistance (u x) (anchor a b) := by
    change coshDistance x (u.symm _) = _
    rw [←hu, u.apply_symm_apply]
  have hz (x : Upper) : Z x.val = ((u x).val 2)⁻¹ := by
    dsimp only [Z]
    simpa only [hF] using (coordinates (u x)).1
  have dF (a b : ℝ) : DifferentiableAt ℝ (F a b) p.val := probe_diff _ _
  have dZ : DifferentiableAt ℝ Z p.val := (dF _ _ |>.add (dF _ _)).sub ((dF _ _).const_mul 2)
  have nz : Z p.val ≠ 0 := by rw [hz]; exact inv_ne_zero (u p).property.ne'
  have h0 (x : Upper) : (F (-1) 0 x.val - F 1 0 x.val)/(2*Z x.val) = (u x).val 0 := by
    simp only [hF,hz,(coordinates (u x)).2.1]
    field_simp [(u x).property.ne'] <;> ring
  have h1 (x : Upper) : (F 0 (-1) x.val - F 0 1 x.val)/(2*Z x.val) = (u x).val 1 := by
    simp only [hF,hz,(coordinates (u x)).2.2]
    field_simp [(u x).property.ne'] <;> ring
  have quot (a b c d : ℝ) : DifferentiableAt ℝ (fun x => (F a b x - F c d x)/(2*Z x)) p.val := by
    simp only [div_eq_mul_inv]
    exact ((dF a b).sub (dF c d)).mul ((dZ.const_mul 2).inv (mul_ne_zero (by norm_num) nz))
  apply differentiableAt_pi.mpr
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

private def squared (v : Coordinates) : ℝ := ∑ i,(v i)^2

private theorem continuous_squared : Continuous squared := by unfold squared; fun_prop

private theorem squared_smul (v : Coordinates) (a : ℝ) : squared (a • v) = a^2*squared v := by
  simp [squared, Finset.mul_sum,mul_pow]

private theorem ratio (u : Upper ≃ₜ Upper)
    (hu : ∀ p q, coshDistance (u p) (u q)=coshDistance p q) (p q : Upper) :
    squared ((u q).val-(u p).val) =
      ((u q).val 2*(u p).val 2)/(q.val 2*p.val 2)*squared (q.val-p.val) := by
  have e := hu q p
  simp only [coshDistance,add_right_inj] at e
  change _= _ / _ * (∑ i, (q.val i - p.val i)^2)
  unfold squared
  simp only [Pi.sub_apply]
  field_simp [q.property.ne',p.property.ne',(u q).property.ne',(u p).property.ne'] at e ⊢
  linarith

/-- The differential scales Euclidean lengths by the ratio of the output and input heights. -/
theorem conformal (u : Upper ≃ₜ Upper)
    (hu : ∀ p q, coshDistance (u p) (u q)=coshDistance p q) (p : Upper) (v : Coordinates) :
    squared (fderiv ℝ (lift u) p.val v) = ((u p).val 2 / p.val 2)^2*squared v := by
  let line : ℝ → Coordinates := fun t => p.val+t • v
  have dl : HasDerivAt line v 0 := by
    simpa [line] using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add p.val
  have dl0 : line 0 = p.val := by simp [line]
  have d := (differentiable u hu p).hasFDerivAt
  have l := ((dl0.symm ▸ d).comp_hasDerivAt (0:ℝ) dl).tendsto_slope_zero
  have c : Tendsto (fun t : ℝ => (lift u (line t)) 2) (𝓝[≠] 0) (𝓝 ((u p).val 2)) := by
    have h := ((continuous_apply 2).continuousAt.comp ((dl0.symm ▸ d.continuousAt).comp dl.continuousAt)).tendsto
    simpa [Function.comp_def,dl0] using h.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have b : Tendsto (fun t => line t 2) (𝓝[≠] 0) (𝓝 (p.val 2)) := by
    simpa [Function.comp_def,dl0] using ((continuous_apply 2).continuousAt.comp dl.continuousAt).tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have hc := (((c.mul_const ((u p).val 2)).div (b.mul_const (p.val 2))
    (mul_ne_zero p.property.ne' p.property.ne')).mul_const (squared v))
  have near : ∀ᶠ t in 𝓝[≠] (0:ℝ), line t ∈ half :=
    (dl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (dl0.symm ▸ open_half.mem_nhds p.property)
  have eqn : (fun t : ℝ => squared (t⁻¹ • (lift u (line t) - lift u (line 0)))) =ᶠ[𝓝[≠] 0]
      (fun t => (lift u (line t) 2 * (u p).val 2) / (line t 2 * p.val 2) * squared v) := by
    filter_upwards [near,self_mem_nhdsWithin] with t ht nt
    have ne : t≠0 := nt
    let q : Upper := ⟨line t, ht⟩
    rw [dl0, lift_val u p, show lift u (line t) = (u q).val from lift_val u q,
      squared_smul, ratio u hu p q]
    have dif : q.val-p.val=t • v := by simp [q,line]
    rw [dif,squared_smul]
    change _ = (u q).val 2 * (u p).val 2 / (q.val 2 * p.val 2) * squared v
    field_simp [ne]
  have e := tendsto_nhds_unique_of_eventuallyEq (continuous_squared.continuousAt.tendsto.comp l) hc (by simpa only [Function.comp_def,zero_add,Pi.div_apply] using eqn)
  rw [div_pow,pow_two,pow_two]
  simpa only [dl0] using e

private theorem gram (L : Coordinates →ₗ[ℝ] Coordinates) (s : ℝ)
    (h : ∀ v,squared (L v) = s^2 * squared v) :
    (LinearMap.toMatrix' L).transpose * LinearMap.toMatrix' L = s^2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  classical
  let b (i : Fin 3) : Coordinates := Pi.single i 1
  have pair (x y : Coordinates) : ∑ k,L x k * L y k = s^2 * ∑ k,x k*y k := by
    have e:=h (x+y)
    simp only [squared,Fin.sum_univ_three,Pi.add_apply,map_add] at e
    have a:=h x
    have b':=h y
    simp only [squared,Fin.sum_univ_three] at a b' ⊢
    linarith only [show 2 * ((L x 0 * L y 0 + L x 1 * L y 1 + L x 2 * L y 2) -
      s^2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)) = 0 by linear_combination e - a - b']
  ext i j
  change (∑ k, L (b i) k * L (b j) k) = _
  rw [pair]
  by_cases ij:i=j
  · subst j; simp [b,Pi.single_apply]
  · simp [b,Pi.single_apply,ij,Ne.symm ij]

/-- The absolute Euclidean Jacobian of every hyperbolic isometry is the cube of its height ratio. -/
theorem jacobian (u : Upper ≃ₜ Upper)
    (hu : ∀ p q, coshDistance (u p) (u q)=coshDistance p q) (p : Upper) :
    |(fderiv ℝ (lift u) p.val).det| = ((u p).val 2 / p.val 2)^3 := by
  let L := fderiv ℝ (lift u) p.val
  let s := (u p).val 2 / p.val 2
  have h := congrArg Matrix.det (gram L.toLinearMap s (conformal u hu p))
  simp only [Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix',Matrix.det_smul,
    Fintype.card_fin, Matrix.det_one,mul_one] at h
  have pos : 0≤s^3 := pow_nonneg (div_pos (u p).property p.property).le _
  change |L.toLinearMap.det| = s^3
  apply (sq_eq_sq₀ (abs_nonneg _) pos).mp
  rw [sq_abs, sq]
  linear_combination h

end HyperJacobian
end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian

#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.HyperJacobian.jacobian
