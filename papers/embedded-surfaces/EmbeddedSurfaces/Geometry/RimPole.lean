import EmbeddedSurfaces.Geometry.RimLocal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The inverse-height coordinate of a punctured curve in inversion
coordinates. Both ends are treated in the same inverse chart at zero. -/
noncomputable section
open Set Filter MeasureTheory Manifold
open scoped ContDiff Topology Interval
namespace EmbeddedSurfaces.Geometry.Rim.Pole

/-- Euclidean squared length in the three real coordinates of the slice. -/
def sqLength (v : Slice) := v.1^2 + v.2.re^2 + v.2.im^2

def height (v : Slice) := v.1 / sqLength v

/-- The removable divided difference of a smooth curve based at zero. -/
def velocity (a : ℝ → Slice) (x : ℝ) : Slice := ∫ t in (0:ℝ)..1, deriv a (t*x)

theorem velocity_smooth {a : ℝ → Slice} (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (velocity a) := by
  have hd : ContDiff ℝ ∞ (deriv a) := ha.deriv'
  have hf : ContDiff ℝ ∞ (Function.uncurry (fun (x t : ℝ) => deriv a (t*x))) := by
    change ContDiff ℝ ∞ (fun x : ℝ × ℝ => deriv a (x.2*x.1)); fun_prop
  change ContDiff ℝ ∞ (fun x : ℝ => ∫ t in (0:ℝ)..1, deriv a (t*x))
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact
    hf.parametric_integral (μ := volume) (k := Icc (0:ℝ) 1) (s₀ := Ioc (0:ℝ) 1)
      isCompact_Icc Ioc_subset_Icc_self (measure_Ioc_lt_top.ne)

@[simp] theorem velocity_zero (a : ℝ → Slice) : velocity a 0 = deriv a 0 := by simp [velocity]

theorem mul_velocity {a : ℝ → Slice} (ha : ContDiff ℝ ∞ a) (h0 : a 0 = 0) (x : ℝ) :
    x • velocity a x = a x := by
  have hd : ContDiff ℝ ∞ (deriv a) := ha.deriv'
  have h := intervalIntegral.integral_unitInterval_deriv_eq_sub (f := a) (f' := deriv a) (z₀ := 0) (z₁ := x)
    (hd.continuous.comp (show Continuous (fun t : ℝ => 0 + t • x) by fun_prop)).continuousOn
    (fun t _ => (ha.differentiable (by simp) _).hasDerivAt)
  simpa [velocity,h0,smul_eq_mul] using h

/-- Reciprocal of the axial coordinate of inversion, extended across the
puncture. It takes value zero there. -/
def reciprocal (a : ℝ → Slice) (x : ℝ) := x * (sqLength (velocity a x) / (velocity a x).1)

private theorem sq_smul (x : ℝ) (v : Slice) : sqLength (x • v) = x^2 * sqLength v := by
  simp [sqLength, Complex.real_smul]
  ring

/-- Away from the puncture this is the literal reciprocal of the axial
height after the inversion v ↦ v / |v|². -/
theorem reciprocal_inversion {a : ℝ → Slice} (ha : ContDiff ℝ ∞ a) (h0 : a 0 = 0)
    (x : ℝ) (hx : x ≠ 0) :
    reciprocal a x = (height (a x))⁻¹ := by
  rw [← mul_velocity ha h0 x]
  simp only [reciprocal,height,sq_smul, Prod.smul_fst,smul_eq_mul,inv_div]
  by_cases h : (velocity a x).1 = 0
  · simp [h]
  · field_simp

private def coeff (v : Slice) := sqLength v / v.1

private theorem coeff_smooth {v : Slice} (h : v.1 ≠ 0) : ContDiffAt ℝ ∞ coeff v := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  unfold coeff sqLength
  fun_prop (disch := assumption)

private theorem coeff_ne {v : Slice} (h : v.1 ≠ 0) : coeff v ≠ 0 := by
  have hs : 0 < sqLength v := by
    unfold sqLength
    positivity
  exact div_ne_zero hs.ne' h

/-- In particular no inverse-function assumption about either tail is needed
once the chosen real coordinate is transverse to the tangent plane normal. -/
theorem inverse_height_chart {a : ℝ → Slice} (ha : ContDiff ℝ ∞ a)
    (hv : (deriv a 0).1 ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ, (e : ℝ → ℝ) = reciprocal a ∧ 0 ∈ e.source ∧
      0 ∈ e.target ∧ ContDiffAt ℝ ∞ (e.symm : ℝ → ℝ) 0 := by
  have hV : (velocity a 0).1 ≠ 0 := by simpa using hv
  have hB := (coeff_smooth hV).comp 0 (velocity_smooth ha).contDiffAt
  have hD : ContDiffAt ℝ ∞ (reciprocal a) 0 := contDiffAt_id.mul hB
  have he : HasDerivAt (reciprocal a) (coeff (velocity a 0)) 0 := by
    change HasDerivAt (fun x : ℝ => x * coeff (velocity a x)) (coeff (velocity a 0)) 0
    simpa only [Pi.mul_def, Function.comp_apply,id_eq,one_mul,zero_mul,add_zero, Function.comp_def, reciprocal, coeff] using (hasDerivAt_id (0:ℝ)).mul ((hB.differentiableAt (by simp)).hasDerivAt)
  have inv := he.hasFDerivAt_equiv (coeff_ne hV)
  let e := hD.toOpenPartialHomeomorph (reciprocal a) inv (by simp)
  refine ⟨e,rfl,hD.mem_toOpenPartialHomeomorph_source inv (by simp),?_,?_⟩
  · have htarget : reciprocal a 0 ∈ e.target := hD.image_mem_toOpenPartialHomeomorph_target inv (by simp)
    have hzero : reciprocal a 0 = 0 := zero_mul _
    rwa [hzero] at htarget
  · have hs : ContDiffAt ℝ ∞ (e.symm : ℝ → ℝ) (reciprocal a 0) := hD.to_localInverse inv (by simp)
    have hzero : reciprocal a 0 = 0 := zero_mul _
    rwa [hzero] at hs

/-- Every smooth representative on a neighborhood of the pole has a global
smooth extension agreeing on a smaller neighborhood. This allows the
integral divided difference to be used with an actual local knot chart. -/
theorem extend_germ {a : ℝ → Slice} {U : Set ℝ} (hU : IsOpen U) (h0 : 0 ∈ U)
    (ha : ContDiffOn ℝ ∞ a U) : ∃ b : ℝ → Slice, ContDiff ℝ ∞ b ∧ b =ᶠ[𝓝 0] a := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  let h (t : ℝ) := Real.smoothTransition (2-(2*t/r)^2)
  let p (t : ℝ) := t * h t
  have hp : ContDiff ℝ ∞ p :=
    contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hval (t : ℝ) : p t ∈ U := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq, sub_zero]
    change |t * h t| < r
    by_cases H : |t| < r
    · rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg t) (Real.smoothTransition.le_one _)).trans_lt H
    · have h' : 2 ≤ |2*t/r| := by
        rw [abs_div,abs_mul,abs_of_pos hr,abs_of_pos (by norm_num : (0:ℝ)<2),le_div_iff₀ hr]
        linarith [le_of_not_gt H]
      have hn : 2-(2*t/r)^2 ≤ 0 := by nlinarith [sq_abs (2*t/r)]
      simp [h,Real.smoothTransition.zero_of_nonpos hn,hr]
  refine ⟨a ∘ p, contDiff_iff_contDiffAt.mpr (fun t => (ha.contDiffAt (hU.mem_nhds (hval t))).comp t hp.contDiffAt),?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0 < r/2 by positivity)] with t ht
  have hs : |2*t/r| ≤ 1 := by
    rw [abs_div,abs_mul,abs_of_pos hr,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ hr]
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
    linarith
  have hn : 1 ≤ 2-(2*t/r)^2 := by nlinarith [sq_abs (2*t/r),abs_nonneg (2*t/r)]
  simp [p,h,Real.smoothTransition.one_of_one_le hn]

/-- The same local inverse for an arc defined smoothly just near the pole.
Its agreement with inverse stereographic height holds on both punctured
sides of zero. -/
theorem germ_inverse_height {a : ℝ → Slice} {U : Set ℝ} (hU : IsOpen U) (h0 : 0 ∈ U)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : a 0 = 0) (hv : (deriv a 0).1 ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ, 0 ∈ e.source ∧ 0 ∈ e.target ∧ e 0 = 0 ∧
      ContDiffAt ℝ ∞ (e.symm : ℝ → ℝ) 0 ∧
      (fun x => e x) =ᶠ[𝓝[≠] 0] (fun x => (height (a x))⁻¹) := by
  obtain ⟨b,hb,hba⟩ := extend_germ hU h0 ha
  have hb0 : b 0 = 0 := hba.eq_of_nhds.trans ha0
  have hbv : (deriv b 0).1 ≠ 0 := by rwa [hba.deriv_eq]
  obtain ⟨e,he,hs,ht,hi⟩ := inverse_height_chart hb hbv
  refine ⟨e,hs,ht,?_,hi,?_⟩
  · rw [he]; exact zero_mul _
  · filter_upwards [hba.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hne
    rw [he,reciprocal_inversion hb hb0 x hne,hx]

open scoped InnerProductSpace

/-- Mathlib uses a factor two in each stereographic projection. For opposite
poles their transition is consequently four times Euclidean inversion. -/
theorem antipodal_stereographic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {v : E} (hv : ‖v‖ = 1) (w : (ℝ ∙ v)ᗮ) (hw : w ≠ 0) :
    ((stereographic (v := -v) (by simpa using hv)
      ((stereographic hv).symm w) : (ℝ ∙ (-v))ᗮ) : E) = (4 / ‖w‖^2) • (w : E) := by
  have hi : ⟪v,(w:E)⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  let w' : (ℝ ∙ (-v))ᗮ := ⟨(w:E),Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by simpa using hi)⟩
  have hp : (ℝ ∙ (-v))ᗮ.orthogonalProjectionOnto (w:E) = w' :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w'
  have hq : (ℝ ∙ (-v))ᗮ.orthogonalProjectionOnto v = 0 := by
    have h := Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero (𝕜 := ℝ) (-v)
    simpa using h
  have hvv : ⟪v,v⟫_ℝ = 1 := by simp [hv]
  change ((stereoToFun (-v) (stereoInvFun hv w) : (ℝ ∙ (-v))ᗮ) : E) = _
  rw [stereoToFun_apply, stereoInvFun_apply]
  simp only [innerSL_apply_apply,inner_neg_left,
    hi,hvv, map_smul,map_add,hp,hq,smul_zero,add_zero,
    Submodule.coe_smul_of_tower, smul_smul]
  change _ • (w:E) = _ • (w:E)
  congr 1
  have hn : (0:ℝ) < ‖w‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  set a := ‖w‖^2
  change 0 < a at hn
  have hden : (a+4) ≠ 0 := by positivity
  have hinner : 1 - (a+4)⁻¹ * (-(a-4)) = 2*a/(a+4) := by
    field_simp
    ring
  simp only [smul_eq_mul, neg_zero,mul_zero,zero_add,mul_neg_one]
  rw [hinner]
  field_simp

end EmbeddedSurfaces.Geometry.Rim.Pole
