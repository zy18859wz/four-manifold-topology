import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact

/-! Confinement in a prescribed real interval (end of Theorem 1.1).
Use one invertible smooth linear map for the entire compact family. -/
noncomputable section
namespace SurfaceConcordance
open Set Filter
open scoped Topology
theorem exists_height_confinement {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (h : C(P,ℝ)) (U : Set ℝ) (hU : U ∈ 𝓝 (0:ℝ)) :
    ∃ d : ℝ ≃L[ℝ] ℝ, ContDiff ℝ ⊤ d ∧ ContDiff ℝ ⊤ d.symm ∧ d 0 = 0 ∧
      ∀ z, d (h z) ∈ U := by
  obtain ⟨ε,hε,hu⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨m,hm⟩ := (isCompact_range (continuous_abs.comp h.continuous)).bddAbove
  let M := max m 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let c := ε / M
  have hc : 0 < c := div_pos hε hM
  let d := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc.ne')
  refine ⟨d,d.contDiff,d.symm.contDiff,map_zero d,fun z => hu ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  change |h z * c| < ε
  rw [abs_mul,abs_of_pos hc]
  have hlt : |h z| < M := by
    exact lt_of_le_of_lt (hm (Set.mem_range_self z)) ((le_max_left m 0).trans_lt (lt_add_of_pos_right _ zero_lt_one))
  calc
    |h z| * c < M * c := mul_lt_mul_of_pos_right hlt hc
    _ = ε := by dsimp [c]; field_simp

end SurfaceConcordance
