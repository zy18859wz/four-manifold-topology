import EmbeddedSurfaces.Geometry.SeedTubeMark
import EmbeddedSurfaces.Geometry.SeedDiskNeighborhood
import EmbeddedSurfaces.Geometry.RimPolar

/-! Positive winding of the normal circle of a disk-boundary block, for every
radius in the model coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Manifold
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.DiskMeridian
open DiskChart Rim RimIncidence OAI.AlgebraicTopology.VanKampen
variable {g : ℕ} (i : Fin g) (d : ℝ)

private def offset (z : Circle) := Polar.beta (band i) (-(d*(z:ℂ).im))
private def radial (z : Circle) := 1+offset i d z
private def point (z : Circle) : Space := (0,radial i d z,0)

private theorem in_chart (z : Circle) : point i d z ∈ (chart i).source := by
  simpa [polarRow,point,radial] using band_mem i 1 0 (offset i d z) (by simpa using band_pos i) (Polar.beta_mem (band_pos i) _)

private theorem point_cont : Continuous (point i d) := by
  have hb : Continuous (fun x : ℝ => Polar.beta (band i) x) :=
    (OpenPartialHomeomorph.contDiff_univBall (c := (0:ℝ)) (r := band i) (n := 1)).continuous
  unfold point radial offset
  exact continuous_const.prodMk ((continuous_const.add (hb.comp ((continuous_const.mul
    (Complex.continuous_im.comp continuous_subtype_val)).neg))).prodMk continuous_const)

private def lev (z : Circle) := level g (forward i (point i d z))
private theorem lev_cont : Continuous (lev i d) :=
  (level_smooth g).continuous.comp ((chart i).contMDiffOn_toFun.continuousOn.comp_continuous (point_cont i d) (in_chart i d))

private theorem radial_pos (z : Circle) : 0<radial i d z := by
  have h := Polar.beta_mem (band_pos i) (-(d*(z:ℂ).im))
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt] at h
  unfold radial offset; linarith [h.1,band_lt i]

private theorem beta_factor (v : ℝ) : Polar.beta (band i) v = band i * (Real.sqrt (1+‖v‖^2))⁻¹ * v := by
  unfold Polar.beta OpenPartialHomeomorph.univBall
  rw [dite_eq_left (band_pos i)]
  change (band i) • ((Real.sqrt (1+‖v‖^2))⁻¹ • v) + (0:ℝ) = _
  simp [mul_assoc]

/-- The sign of minus the level is the sign of the imaginary coordinate;
the multiplier is positive even at the two axial points of the circle. -/
theorem level_sign (hd : 0<d) (z : Circle) : ∃ A : ℝ, 0<A ∧ -lev i d z = A*(z:ℂ).im := by
  let v := -(d*(z:ℂ).im)
  let A := (half i 0)^2 * mulFactor i 0 (ord i 0 (radial i d z))
  let B := band i * (Real.sqrt (1+‖v‖^2))⁻¹
  have h := in_chart i d z
  have hp : 0<A := mul_pos (sq_pos_of_pos h.1.2.2) h.2
  have hB : 0<B := mul_pos (band_pos i) (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨A*(radial i d z+1)*B*d,by positivity [radial_pos i d z],?_⟩
  have eqn : lev i d z = A*((radial i d z)^2-1) := by
    change level g (chart i (point i d z)) = _
    simpa [A,point] using level_chart i h
  have hb : radial i d z - 1 = B*v := by
    unfold radial offset; rw [add_sub_cancel_left,beta_factor]
  rw [eqn,show (radial i d z)^2-1=(radial i d z+1)*(radial i d z-1) by ring,hb]
  dsimp only [v]; ring

private theorem exterior (hd : 0<d) (z : Circle) : lev i d z ≠ 0 ∨ d*(z:ℂ).re ≠ 0 := by
  by_contra! h
  obtain ⟨A,hA,e⟩ := level_sign i d hd z
  rw [h.1,neg_zero] at e
  exact z.coe_ne_zero (Complex.ext ((mul_eq_zero.mp h.2).resolve_left hd.ne') ((mul_eq_zero.mp e.symm).resolve_left hA.ne'))

def affine (hd : 0<d) : C(Circle,Complement.Affine g) :=
  ⟨fun z => ⟨(forward i (point i d z),d*(z:ℂ).re),exterior i d hd z⟩,
    (((chart i).contMDiffOn_toFun.continuousOn.comp_continuous (point_cont i d) (in_chart i d)).prodMk
      (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val))).subtype_mk _⟩

private def deform (u : unitInterval × Circle) : ℂ :=
  ⟨((1-u.1.val)*d+u.1.val)*(u.2:ℂ).re,(1-u.1.val)*(-lev i d u.2)+u.1.val*(u.2:ℂ).im⟩

private theorem weight {a : ℝ} (ha : 0<a) (t : unitInterval) : 0<(1-t.val)*a+t.val := by
  by_cases h : t.val=1
  · simp [h]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne t.property.2 h)) ha) t.property.1

private theorem deform_ne (hd : 0<d) (u : unitInterval × Circle) : deform i d u ≠ 0 := by
  intro eqn
  have h := congrArg Complex.im eqn
  have e := congrArg Complex.re eqn
  change ((1-u.1.val)*d+u.1.val)*(u.2:ℂ).re=0 at e
  change (1-u.1.val)*(-lev i d u.2)+u.1.val*(u.2:ℂ).im=0 at h
  obtain ⟨A,hA,hs⟩ := level_sign i d hd u.2
  rw [hs] at h
  apply u.2.coe_ne_zero
  apply Complex.ext ((mul_eq_zero.mp e).resolve_left (weight hd _).ne')
  apply (mul_eq_zero.mp (show ((1-u.1.val)*A+u.1.val)*(u.2:ℂ).im=0 by linarith only [h])).resolve_left (weight hA _).ne'

def homotopy (hd : 0<d) : (Tube.angular.comp (affine i d hd)).Homotopy (ContinuousMap.id Circle) where
  toContinuousMap := Tube.complexDirection ⟨deform i d,by
    let hRe : Continuous (fun u : unitInterval × Circle => ((1-u.1.val)*d+u.1.val)*(u.2:ℂ).re) := (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const |>.add
        (continuous_subtype_val.comp continuous_fst)).mul (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)))
    let hIm : Continuous (fun u : unitInterval × Circle => (1-u.1.val)*(-lev i d u.2)+u.1.val*(u.2:ℂ).im) := ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul ((lev_cont i d).comp continuous_snd).neg).add
        ((continuous_subtype_val.comp continuous_fst).mul (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)))
    exact Complex.equivRealProdCLM.symm.continuous.comp (hRe.prodMk hIm)⟩ (deform_ne i d hd)
  map_zero_left z := by
    apply Subtype.ext; change ‖deform i d (0,z)‖⁻¹ • deform i d (0,z) = _
    have e : deform i d (0,z) = ⟨d*(z:ℂ).re,-lev i d z⟩ := by simp [deform]
    rw [e]; rfl
  map_one_left z := by
    apply Subtype.ext; change ‖deform i d (1,z)‖⁻¹ • deform i d (1,z) = _
    have e : deform i d (1,z) = z := by apply Complex.ext <;> simp [deform]
    simp [e]

def affineEquiv (hd : 0<d) (z : Circle) : Loops Circle z ≃* Loops _ (affine i d hd z) := by
  let m := affine i d hd
  let a := Tube.angular (g := g)
  let e : ContinuousMap.HomotopyEquiv Circle Circle := ⟨a.comp m,.id _,⟨homotopy i d hd⟩,⟨homotopy i d hd⟩⟩
  let x := m z
  have hcomp : Bijective ((onLoops a x).comp (onLoops m z)) := by
    have h : onLoops (a.comp m) z = (onLoops a x).comp (onLoops m z) := MonoidHom.ext (onLoops_comp _ _ _)
    rw [← h]; exact (loopEquiv e z).bijective
  let b := (winding (a x)).toMonoidHom.comp (onLoops a x)
  haveI := Meridian.affine_cyclic x
  have hb : Surjective b := (winding _).surjective.comp (Surjective.of_comp hcomp.2)
  have hi : Injective (onLoops a x) := fun _ _ h => (Meridian.injective_of_cyclic b hb) (congrArg (winding (a x)) h)
  exact MulEquiv.ofBijective _ ((Bijective.of_comp_iff' ⟨hi,Surjective.of_comp hcomp.2⟩ _).mp hcomp)

theorem affineEquiv_apply (hd : 0<d) (z : Circle) (a : Loops Circle z) :
    affineEquiv i d hd z a = onLoops (affine i d hd) z a := rfl

theorem affine_formula (d : ℝ) (hd : 0<d) (z : Circle) : (affine i d hd z).val =
    (forward i (Polar.chart (band i) (1,0,d • (z:ℂ))).1,(Polar.chart (band i) (1,0,d • (z:ℂ))).2) := by
  change (forward i (point i d z),d*(z:ℂ).re) = _
  simp [point,radial,offset,Polar.chart,Polar.radius,Polar.beta,Complex.real_smul]

end EmbeddedSurfaces.Geometry.Seed.DiskMeridian
