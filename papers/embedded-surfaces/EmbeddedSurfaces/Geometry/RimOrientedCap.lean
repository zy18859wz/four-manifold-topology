import EmbeddedSurfaces.Geometry.RimCapComparison
import Mathlib.Topology.Compactification.OnePoint.Basic

/-! The closing half of a tubular neighborhood in the one-point compactification
of the long-knot chart. The max norm fixes both planar end disks pointwise. -/
noncomputable section
open Set Function Filter Topology ContinuousMap
open scoped OnePoint
namespace EmbeddedSurfaces.Geometry.Rim.OrientedCap

def radial (R : ℝ) (x : Slice) : Slice := (R ^ 2 / ‖x‖ ^ 2) • x

theorem norm_radial (R : ℝ) (x : Slice) : ‖radial R x‖ = R ^ 2 / ‖x‖ := by
  by_cases hx : x=0
  · simp [hx,radial]
  have pos := norm_pos_iff.mpr hx
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  field_simp

theorem radial_twice {R : ℝ} (hR : 0<R) (x : Slice) : radial R (radial R x)=x := by
  by_cases hx : x=0
  · simp [hx,radial]
  change (R^2/‖radial R x‖^2) • ((R^2/‖x‖^2) • x) = x
  rw [norm_radial,smul_smul]
  have e : R ^ 2 / (R ^ 2 / ‖x‖) ^ 2 * (R ^ 2 / ‖x‖ ^ 2) = 1 := by
    field_simp [hR.ne',norm_ne_zero_iff.mpr hx]
  rw [e,one_smul]

def pole (R : ℝ) (x : Slice) : OnePoint Slice := if x=0 then ∞ else ↑(radial R x)

theorem pole_injective {R : ℝ} (hR : 0<R) : Injective (pole R) := by
  intro x y h
  by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp_all [pole]
  exact (show Involutive (radial R) from radial_twice hR).injective h

theorem pole_fixed {R : ℝ} (hR : 0<R) {x : Slice} (hx : ‖x‖=R) : pole R x=↑x := by
  have hz : x ≠ 0 := norm_ne_zero_iff.mp (hx ▸ hR.ne')
  simp [pole,hz,radial,hx,hR.ne']

theorem continuous_pole {R : ℝ} (hR : 0<R) : Continuous (pole R) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    rw [← continuousWithinAt_compl_self]
    change Tendsto (pole R) (𝓝[≠] 0) (𝓝 (pole R 0))
    rw [show pole R 0=∞ from if_pos rfl]
    have hn : Tendsto (fun y : Slice => ‖radial R y‖) (𝓝[≠] 0) atTop := by
      simp only [norm_radial,div_eq_mul_inv]
      exact tendsto_norm_nhdsNE_zero.inv_tendsto_nhdsGT_zero.const_mul_atTop (sq_pos_of_pos hR)
    have hc : Tendsto (radial R) (𝓝[≠] 0) (coclosedCompact Slice) := by
      rw [coclosedCompact_eq_cocompact,←Metric.cobounded_eq_cocompact,←tendsto_norm_atTop_iff_cobounded]
      exact hn
    apply (OnePoint.tendsto_coe_infty.comp hc).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (if_neg hy).symm
  · have localEq : pole R =ᶠ[𝓝 x] fun y => (↑(radial R y) : OnePoint Slice) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      exact if_neg hy
    apply ContinuousAt.congr_of_eventuallyEq _ localEq
    apply OnePoint.continuous_coe.continuousAt.comp
    unfold radial
    fun_prop (disch := positivity)

end EmbeddedSurfaces.Geometry.Rim.OrientedCap
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.continuous_pole
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.pole_injective
