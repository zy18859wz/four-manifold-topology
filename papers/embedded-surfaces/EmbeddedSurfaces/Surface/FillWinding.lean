import EmbeddedSurfaces.Surface.FillDetector
import EmbeddedSurfaces.Topology.RimIncidence
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Circle tests remain essential under homotopy and cannot omit −1. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped ComplexConjugate
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
namespace Degree
theorem misses (f : C(Circle,Circle)) (h : ∀ z, f z≠ -1) : f.Nullhomotopic := by
  have admissible (z : Circle) : (f z:ℂ)∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    by_contra! p
    apply h z; apply Subtype.ext; apply Complex.ext
    · change (f z:ℂ).re = -1
      have sq:=Cycles.vector_sq (f z)
      change (f z:ℂ).re^2+(f z:ℂ).im^2=1 at sq
      rw [p.2] at sq
      nlinarith [sq_nonneg ((f z:ℂ).re+1)]
    · exact p.2
  have ct : Continuous (fun z => Complex.arg (f z:ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ((Complex.continuousAt_arg (admissible z)).comp continuousAt_subtype_val).comp f.continuous.continuousAt
  refine ⟨1,⟨⟨⟨fun q => Circle.exp ((1-q.1.val)*Complex.arg (f q.2:ℂ)),Circle.exp.continuous.comp
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (ct.comp continuous_snd))⟩,?_,?_⟩⟩⟩
  · intro z; simp [Circle.exp_arg]
  · intro z; simp

theorem homeo_essential (e : Circle ≃ₜ Circle) : ¬ (e : C(Circle,Circle)).Nullhomotopic := by
  intro h
  have idNull := h.comp_left (e.symm : C(Circle,Circle))
  have eqn : (e : C(Circle,Circle)).comp (e.symm : C(Circle,Circle)) = ContinuousMap.id Circle :=
    ContinuousMap.ext (fun z => e.apply_symm_apply z)
  rw [eqn] at idNull
  letI := (contractible_iff_id_nullhomotopic Circle).mpr idNull
  have clash := (RimIncidence.winding 1).symm.injective
    (Subsingleton.elim ((RimIncidence.winding 1).symm (.ofAdd 0)) ((RimIncidence.winding 1).symm (.ofAdd 1)))
  exact Int.zero_ne_one (congrArg Multiplicative.toAdd clash)

private def shrink (L : ℝ) (e : Circle ≃ₜ Circle) (q : unitInterval × Circle) : ℂ :=
  (1-(q.1.val:ℂ))+(L:ℂ)*(e q.2:ℂ)
private theorem shrink_nz {L : ℝ} (hl : 1<L) (e : Circle ≃ₜ Circle) (q : unitInterval × Circle) : shrink L e q≠0 := by
  intro h
  have eqn : (L:ℂ)*(e q.2:ℂ) = -((1:ℂ)-(q.1.val:ℂ)) := by unfold shrink at h; linear_combination h
  have a:=congrArg norm eqn
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,abs_of_pos (by linarith), norm_neg,
    ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr q.1.property.2)] at a
  linarith [q.1.property.1]

theorem circle_test {X : Type} [TopologicalSpace X] (f : C(X,ℂ)) (nz : ∀ x,f x≠0) (c : C(Circle,X))
    (L : ℝ) (hL : 1<L) (e : Circle ≃ₜ Circle) (formula : ∀ z, f (c z)=1+(L:ℂ)*(e z:ℂ)) :
    ¬ ((Tube.complexDirection f nz).comp c).Nullhomotopic := by
  let h : ((Tube.complexDirection f nz).comp c).Homotopy (e : C(Circle,Circle)) :=
    { toContinuousMap := Tube.complexDirection ⟨shrink L e,by
        unfold shrink; have := e.continuous; fun_prop⟩ (shrink_nz hL e)
      map_zero_left z := by
        apply Subtype.ext
        change ‖shrink L e (0,z)‖⁻¹ • shrink L e (0,z) = ‖f (c z)‖⁻¹ • f (c z)
        have eqn : shrink L e (0,z) = f (c z) := by simp [shrink,formula]
        rw [eqn]
      map_one_left z := by
        apply Subtype.ext
        change ‖shrink L e (1,z)‖⁻¹ • shrink L e (1,z)=(e z:ℂ)
        have eqn : shrink L e (1,z) = (L:ℂ)*(e z:ℂ) := by simp [shrink]
        rw [eqn,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith),Circle.norm_coe,mul_one,Complex.real_smul]
        push_cast; field_simp [show L≠0 by linarith] }
  rintro ⟨y,k⟩
  exact homeo_essential e ⟨y, Homotopic.trans ⟨h.symm⟩ k⟩

end Degree
namespace Detector
variable {g : ℕ} (i : Fin g)
theorem essential_a : ¬ ((phase i).comp (Cycles.holeCycle i)).Nullhomotopic := by
  apply Degree.circle_test _ (nz i) _ _ (width i) (Homeomorph.mulLeft (-1:Circle))
  intro z; rw [on_a]; change 1-_=1+_*(↑((-1:Circle)*z):ℂ)
  push_cast; ring

theorem essential_b {j : Fin g} (h : j.val=i.val+1) : ¬ ((phase i).comp (Cycles.holeCycle j)).Nullhomotopic :=
  Degree.circle_test _ (nz i) _ _ (width i) (Homeomorph.inv Circle) (on_b i h)

end Detector
end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.Detector.essential_a
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.Detector.essential_b
