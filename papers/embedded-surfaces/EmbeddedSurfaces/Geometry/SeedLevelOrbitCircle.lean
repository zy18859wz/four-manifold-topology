import EmbeddedSurfaces.Geometry.SeedLevelOrbitPeriod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Each component has a one-to-one parametrization by the standard smooth circle. -/
noncomputable section
open Set Function Topology Manifold Real
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨by simp⟩

/-- The local angular lift based at z, allowing a positive change of time scale. -/
private def angularChart (z : Circle) {k : ℝ} (hk : 0 < k) :
    PartialDiffeomorph (𝓡 1) 𝓘(ℝ,ℝ) Circle ℝ ∞ := by
  let a := (z : ℂ).arg
  let clock := fun w : Circle => k * ((↑(w/z) : ℂ).arg + a)
  let angle := fun t : ℝ => t / k - a
  let U := {w : Circle | (↑(w/z) : ℂ) ∈ Complex.slitPlane}
  let V := angle ⁻¹' Ioo (-π) π
  have cancel (b : ℝ) : angle (k*(b+a)) = b := by dsimp [angle]; field_simp; ring
  have smooth_div : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun w : Circle => ((w / z : Circle) : ℂ)) :=
    (contMDiff_coe_sphere (E:=ℂ) (n:=1)).comp (contMDiff_id.div contMDiff_const)
  have smooth_angle : ContDiff ℝ ∞ angle := (contDiff_id.div_const k).sub contDiff_const
  exact
    { toFun := clock
      invFun := fun t => Circle.exp (angle t) * z
      source := U
      target := V
      map_source' := by
        intro w hw
        change angle (k * ((↑(w/z) : ℂ).arg + a)) ∈ Ioo (-π) π
        rw [cancel]
        exact ⟨Complex.neg_pi_lt_arg _,lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hw)⟩
      map_target' := by
        intro t ht
        change (↑(Circle.exp (angle t) * z / z) : ℂ) ∈ Complex.slitPlane
        rw [mul_div_cancel_right]
        exact Complex.mem_slitPlane_iff_arg.mpr ⟨by rw [Circle.arg_exp ht.1 ht.2.le]; exact ht.2.ne,
          (Circle.exp (angle t)).coe_ne_zero⟩
      left_inv' := by
        intro w _
        change Circle.exp (angle (k*((↑(w/z) : ℂ).arg + a)))*z = w
        rw [cancel,Circle.exp_arg,div_mul_cancel]
      right_inv' := by
        intro t ht
        change k * ((↑(Circle.exp (angle t) * z / z) : ℂ).arg + a) = t
        rw [mul_div_cancel_right,Circle.arg_exp ht.1 ht.2.le]
        dsimp [angle]; field_simp; ring
      open_source := Complex.isOpen_slitPlane.preimage smooth_div.continuous
      open_target := isOpen_Ioo.preimage smooth_angle.continuous
      contMDiffOn_toFun := by
        intro w hw
        have hl := ((Complex.contDiffAt_log (n:=∞) hw).restrict_scalars ℝ).contMDiffAt.comp w (smooth_div w)
        have hi := Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp w hl
        have affine : ContDiff ℝ ∞ (fun r : ℝ => k*(r+a)) := contDiff_const.mul (contDiff_id.add contDiff_const)
        simpa only [clock,Function.comp_def,Complex.imCLM_apply,Complex.log_im] using
          (affine.contMDiff.contMDiffAt.comp w hi).contMDiffWithinAt (s:=U)
      contMDiffOn_invFun := ((contMDiff_circleExp.comp smooth_angle.contMDiff).mul contMDiff_const).contMDiffOn }

variable {g : ℕ} (D : Data g) (p : D.Curve)

private theorem angle_eq_time {T : ℝ} (hT : 0 < T) (hP : AddSubgroup.zmultiples T = periods D p)
    (a b : ℝ) : orbit D p (T/(2*π)*a) = orbit D p (T/(2*π)*b) ↔ Circle.exp a = Circle.exp b := by
  rw [eq_iff_period,← hP,AddSubgroup.mem_zmultiples_iff,Circle.exp_eq_exp]
  have npi := Real.pi_ne_zero
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,?_⟩
    rw [zsmul_eq_mul] at h
    field_simp at h
    linarith
  · rintro ⟨m,rfl⟩
    refine ⟨m,?_⟩
    rw [zsmul_eq_mul]
    field_simp
    ring

/-- A smooth embedded circle, through the prescribed point at parameter one,
whose image is exactly that point's connected component in the joint locus. -/
theorem traversal (D : Data g) (p : D.Curve) :
    ∃ c : Circle → D.Curve, c 1 = p ∧ Injective c ∧
      IsLocalDiffeomorph (𝓡 1) 𝓘(ℝ,ℝ) ∞ c ∧ range c = connectedComponent p := by
  obtain ⟨T,hT,hP⟩ := period_exists D p
  let k := T/(2*π)
  have hk : 0 < k := by dsimp [k]; positivity
  let c := fun z : Circle => orbit D p (k*(z:ℂ).arg)
  have eval (a : ℝ) : c (Circle.exp a) = orbit D p (k*a) :=
    (angle_eq_time D p hT hP _ a).mpr (Circle.exp_arg _)
  refine ⟨c,by simp [c],?_,?_,?_⟩
  · intro z w h
    simpa using (angle_eq_time D p hT hP _ _).mp h
  · intro z
    let d := angularChart z hk
    have dz : z ∈ d.source := by change ((↑(z/z) : ℂ)) ∈ Complex.slitPlane; simp
    obtain ⟨e,he,agree⟩ := localDiffeomorph D p (d z)
    refine ⟨d.trans e,⟨dz,he⟩,?_⟩
    intro w hw
    trans orbit D p (d w)
    · apply (angle_eq_time D p hT hP _ _).mpr
      rw [Circle.exp_add,Circle.exp_arg,Circle.exp_arg,Circle.exp_arg,div_mul_cancel]
    · exact agree hw.2
  · rw [← range_component D p]
    ext q
    refine ⟨fun ⟨z,hz⟩ => ⟨_,hz⟩,?_⟩
    rintro ⟨t,rfl⟩
    exact ⟨Circle.exp (t/k),(eval _).trans (by rw [mul_div_cancel₀ _ hk.ne'])⟩

end EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit.traversal
