import EmbeddedSurfaces.Geometry.SeedTube
import Mathlib.Analysis.Calculus.DSlope

/-! The angular degree of the global tube in the coordinates (height,-level). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.Tube
open Set Filter Function Topology OAI.AlgebraicTopology.VanKampen RimIncidence
variable {g : ℕ} (s : surface g)

private def line (v : ℝ) := level g (s.val + v • Frame.outward g s.val)
private theorem line_zero : line s 0 = 0 := by simpa only [line,zero_smul,add_zero] using (show level g s.val = 0 from s.property)
private theorem line_deriv : HasDerivAt (line s) 1 0 := by
  have d := ((level_smooth g).differentiable (by simp) s.val).hasFDerivAt
  have t := ((hasDerivAt_id (0:ℝ)).smul_const (Frame.outward g s.val)).const_add s.val
  simp only [id_eq,zero_smul,add_zero,one_smul] at t
  have d' : HasFDerivAt (level g) (Frame.derivative g s.val) (s.val + (0:ℝ) • Frame.outward g s.val) := by rw [zero_smul,add_zero]; exact d
  have h := d'.comp_hasDerivAt 0 t
  change HasDerivAt (line s) (Frame.derivative g s.val (Frame.outward g s.val)) 0 at h
  rw [Frame.outward_unit] at h; exact h

private def radius (g : ℕ) := (width_exists g).choose
private def factor (t : ℝ) := radius g / Real.sqrt (1 + ‖t‖^2)
private theorem factor_pos (t : ℝ) : 0 < factor (g := g) t :=
  div_pos ((width_exists g).choose_spec.1) (Real.sqrt_pos.2 (by positivity))
private theorem factor_cont : Continuous (factor (g := g)) := by
  unfold factor; fun_prop (disch := intro t; positivity)
private theorem beta_eq (t : ℝ) : beta g t = factor (g := g) t * t := by
  rw [beta_formula]; simp [factor,radius,div_eq_mul_inv,mul_assoc]
private def ratio (t : ℝ) := dslope (line s) 0 (beta g t) * factor (g := g) t
private theorem line_beta (t : ℝ) : line s (beta g t) = ratio s t * t := by
  have h := sub_smul_dslope (line s) 0 (beta g t)
  simp only [line_zero,sub_zero,smul_eq_mul] at h
  rw [← h,ratio,beta_eq]; ring
private theorem ratio_pos (t : ℝ) : 0 < ratio s t := by
  have hc : Continuous (dslope (line s) 0) := continuousOn_univ.mp ((continuousOn_dslope univ_mem).2
    ⟨((level_smooth g).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn,(line_deriv s).differentiableAt⟩)
  have cb : Continuous (beta g) := by
    change Continuous (fun t => beta g t)
    simp_rw [beta_eq]; exact (factor_cont (g := g)).mul continuous_id
  have cr : Continuous (ratio s) := (hc.comp cb).mul factor_cont
  have h0 : 0 < ratio s 0 := by simp [ratio,beta_zero,dslope_same,(line_deriv s).deriv,factor_pos]
  by_contra! hn
  obtain ⟨y,hy⟩ := intermediate_value_univ t 0 cr (show (0:ℝ) ∈ Icc _ _ from ⟨hn,h0.le⟩)
  have hz : line s (beta g y) = 0 := by rw [line_beta,hy,zero_mul]
  have yy : y = 0 := off_core g hz
  exact h0.ne' (yy ▸ hy)

def complexDirection {X : Type*} [TopologicalSpace X] (f : C(X,ℂ)) (hn : ∀ x, f x ≠ 0) : C(X,Circle) :=
  (RimShell.direction (-1)).comp ⟨fun x => ⟨(0,f x),hn x,(neg_lt_zero.mpr zero_lt_one).trans_le (norm_nonneg _)⟩,
    (continuous_const.prodMk f.continuous).subtype_mk _⟩

private theorem fiber_mem (z : Circle) : level g (affine g (s,(z:ℂ))).1 ≠ 0 ∨ (affine g (s,(z:ℂ))).2 ≠ 0 := by
    change line s (beta g (-(z:ℂ).im)) ≠ 0 ∨ (z:ℂ).re ≠ 0
    by_contra! h
    have hi := off_core g h.1
    exact z.coe_ne_zero (Complex.ext h.2 (neg_eq_zero.mp hi))

def affineFiber : C(Circle,Complement.Affine g) :=
  ⟨fun z => ⟨affine g (s,(z:ℂ)),fiber_mem s z⟩,
    ((affine_open g).continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩

def angular : C(Complement.Affine g,Circle) :=
  complexDirection ⟨fun x => ⟨x.val.2,-level g x.val.1⟩, Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_snd.comp continuous_subtype_val).prodMk (((level_smooth g).continuous.comp (continuous_fst.comp continuous_subtype_val)).neg))⟩
    fun x h => x.property.elim (fun n => n (neg_eq_zero.mp (congrArg Complex.im h))) (fun n => n (congrArg Complex.re h))

private def deform (u : unitInterval × Circle) : ℂ :=
  ⟨(u.2:ℂ).re, (1-u.1.val) * (-line s (beta g (-(u.2:ℂ).im))) + u.1.val * (u.2:ℂ).im⟩
private theorem deform_nonzero (u : unitInterval × Circle) : deform s u ≠ 0 := by
  intro eqn
  have h := congrArg Complex.im eqn
  have hr : (u.2:ℂ).re = 0 := congrArg Complex.re eqn
  change (1-u.1.val)*(-line s (beta g (-(u.2:ℂ).im))) + u.1.val * (u.2:ℂ).im = 0 at h
  rw [line_beta] at h
  have hp := ratio_pos s (-(u.2:ℂ).im)
  have hk : 0 < (1-u.1.val)*ratio s (-(u.2:ℂ).im) + u.1.val := by
    by_cases hh : u.1.val = 1
    · simp [hh]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne u.1.property.2 hh)) hp) u.1.property.1
  apply u.2.coe_ne_zero; apply Complex.ext hr
  exact (mul_eq_zero.mp (show ((1-u.1.val)*ratio s (-(u.2:ℂ).im) + u.1.val) * (u.2:ℂ).im = 0 by linarith only [h])).resolve_left hk.ne'

def angularHomotopy : (angular.comp (affineFiber s)).Homotopy (ContinuousMap.id Circle) where
  toContinuousMap := complexDirection ⟨deform s,by
    have cb : Continuous (beta g) := by
      change Continuous (fun t => beta g t)
      simp_rw [beta_eq]; exact (factor_cont (g := g)).mul continuous_id
    have cl : Continuous (line s) := (level_smooth g).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    exact Complex.equivRealProdCLM.symm.continuous.comp ((Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul ((cl.comp (cb.comp (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)).neg)).neg) |>.add ((continuous_subtype_val.comp continuous_fst).mul (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)))))⟩ (deform_nonzero s)
  map_zero_left z := by
    apply Circle.ext
    change ‖deform s (0,z)‖⁻¹ • deform s (0,z) = _
    have e : deform s (0,z) = ⟨(z:ℂ).re,-line s (beta g (-(z:ℂ).im))⟩ := by simp [deform]
    rw [e]; rfl
  map_one_left z := by
    apply Circle.ext
    change ‖deform s (1,z)‖⁻¹ • deform s (1,z) = _
    have e : deform s (1,z) = z := by apply Complex.ext <;> simp [deform]
    simp [e]

/-- The actual global tube fiber generates the affine complement group. -/
def fiberEquiv (z : Circle) : Loops Circle z ≃* Loops _ (affineFiber s z) := by
  let m := affineFiber s
  let a := angular (g := g)
  let e : ContinuousMap.HomotopyEquiv Circle Circle :=
    { toFun := a.comp m, invFun := ContinuousMap.id Circle,
      left_inv := ⟨angularHomotopy s⟩, right_inv := ⟨angularHomotopy s⟩ }
  let x := m z
  have hcomp : Bijective ((onLoops a x).comp (onLoops m z)) := by
    have f : onLoops (a.comp m) z = (onLoops a x).comp (onLoops m z) := MonoidHom.ext (onLoops_comp _ _ _)
    rw [← f]; exact (loopEquiv e z).bijective
  let b := (winding (a x)).toMonoidHom.comp (onLoops a x)
  haveI := Meridian.affine_cyclic x
  have hb : Surjective b := (winding _).surjective.comp (Surjective.of_comp hcomp.2)
  have hi : Injective (onLoops a x) := fun _ _ h => (Meridian.injective_of_cyclic b hb) (congrArg (winding (a x)) h)
  exact MulEquiv.ofBijective _ ((Bijective.of_comp_iff' ⟨hi,Surjective.of_comp hcomp.2⟩ _).mp hcomp)

variable (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)

/-- The based homomorphism of the parametrized normal circle, in the standard sphere. -/
def roundFiberEquiv (z : Circle) : Loops Circle z ≃* Loops _ ((framed g p L).boundary (s,z)) :=
  (fiberEquiv s z).trans (Complement.inclusionEquiv g p L _)

theorem roundFiber_apply (z : Circle) (x : Loops Circle z) :
    roundFiberEquiv s p L z x = onLoops ((framed g p L).boundary.comp (Boundary.fiber s)) z x := by
  change Complement.inclusionEquiv g p L _ (onLoops (affineFiber s) z x) = _
  rw [Complement.inclusion_apply,← onLoops_comp]
  rfl

/-- The circle parametrization in the constructed tube is positive for this
cyclic marking, in the ordered normal coordinates (height, minus level). -/
def tubeCharacter : Loops _ ((framed g p L).boundary (s,1)) ≃* Zc :=
  (roundFiberEquiv s p L 1).symm.trans (winding 1)

theorem positive_fiber : tubeCharacter s p L (Boundary.meridian (framed g p L).boundary s) = .ofAdd 1 := by
  unfold Boundary.meridian RimIncidence.meridian
  rw [← roundFiber_apply]; simp [tubeCharacter]

end EmbeddedSurfaces.Geometry.Seed.Tube
