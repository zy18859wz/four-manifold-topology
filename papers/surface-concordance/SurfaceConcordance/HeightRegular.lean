import SurfaceConcordance.HeightLabelCount
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Analytic hypotheses for the circle calculation. Smoothness near the
zero and a nonzero derivative give local injectivity. A derivative at one
point already determines which sign transition occurs in that parameter. -/
noncomputable section
namespace SurfaceConcordance
open Filter Topology Set
open scoped Classical

namespace Raised
variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    (A : C(M,X × I)) (h : C(M,ℝ))

theorem simple_in_chart (q : OrderedDouble A) (e : OpenPartialHomeomorph (OrderedDouble A) ℝ)
    (mem : q ∈ e.source) (c : ContDiffAt ℝ 1 (delta A h ∘ e.symm) (e q))
    (d : ℝ) (ne : d ≠ 0) (hd : HasDerivAt (delta A h ∘ e.symm) d (e q)) :
    ∃ U ∈ 𝓝 q, InjOn (delta A h) U := by
  have strict := c.hasStrictDerivAt hd one_ne_zero
  let v := strict.localInverse (delta A h ∘ e.symm) d (e q) ne
  have h₀ : ∀ᶠ r in 𝓝 q, v (delta A h r) = e r := by
    filter_upwards [e.open_source.mem_nhds mem,
      (e.continuousAt mem).eventually (strict.eventually_left_inverse ne)] with r hr h
    rwa [Function.comp_apply,e.left_inv hr] at h
  refine ⟨e.source ∩ {r | v (delta A h r) = e r},inter_mem (e.open_source.mem_nhds mem) h₀,?_⟩
  intro x hx y hy eq
  exact e.injOn hx.1 hy.1 (hx.2.symm.trans ((congrArg v eq).trans hy.2))

theorem simple_of_regular (regular : ∀ q ∈ zeroes A h,
    ∃ e : OpenPartialHomeomorph (OrderedDouble A) ℝ, q ∈ e.source ∧
      ContDiffAt ℝ 1 (delta A h ∘ e.symm) (e q) ∧
      ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (delta A h ∘ e.symm) d (e q)) :
    ∀ q, delta A h q = 0 → ∃ U ∈ 𝓝 q, InjOn (delta A h) U := by
  intro q hq
  obtain ⟨e,mem,c,d,ne,hd⟩ := regular q hq
  exact simple_in_chart A h q e mem c d ne hd
end Raised

namespace HeightCrossings
variable (a : C(I,ℝ))

def extend (x : ℝ) := a (Set.projIcc 0 1 zero_le_one x)
theorem extend_eq (t : I) : extend a t = a t := by simp [extend]

theorem step_of_derivative (x : Roots a) (d : ℝ) (ne : d ≠ 0)
    (hd : HasDerivAt (extend a) d x.val) :
    ∀ᶠ t in 𝓝 x.val, positive (a t) = step x.val (decide (0 < d)) t := by
  rcases ne.lt_or_gt with neg|pos
  · have h := (continuous_subtype_val.continuousAt (x:=x.val)).eventually
      (eventually_nhdsWithin_iff.mp (hd.tendsto_slope.eventually (gt_mem_nhds neg)))
    filter_upwards [h] with t ht
    have w : ¬0 < d := not_lt.mpr neg.le
    by_cases eq : t = x.val
    · subst t; simp [positive,step,x.property]
    have u : slope (extend a) (x.val:ℝ) t < 0 := ht (fun e => eq (Subtype.ext e))
    rw [slope_def_field,extend_eq,extend_eq,x.property,sub_zero] at u
    have iff : 0 < a t ↔ t < x.val := by
      rcases div_neg_iff.mp u with h|h
      · exact iff_of_true h.1 (show (t : ℝ) < (x.val : ℝ) from sub_neg.mp h.2)
      · exact iff_of_false (not_lt.mpr h.1.le) (not_lt.mpr (sub_pos.mp h.2).le)
    simp [positive,step,w,iff]
  · have h := (continuous_subtype_val.continuousAt (x:=x.val)).eventually
      (eventually_nhdsWithin_iff.mp (hd.tendsto_slope.eventually (lt_mem_nhds pos)))
    filter_upwards [h] with t ht
    by_cases eq : t = x.val
    · subst t; simp [positive,step,x.property]
    have u : 0 < slope (extend a) (x.val:ℝ) t := ht (fun e => eq (Subtype.ext e))
    rw [slope_def_field,extend_eq,extend_eq,x.property,sub_zero] at u
    have iff : 0 < a t ↔ x.val < t := by
      rcases div_pos_iff.mp u with h|h
      · exact iff_of_true h.1 (show (x.val : ℝ) < (t : ℝ) from sub_pos.mp h.2)
      · exact iff_of_false (not_lt.mpr h.1.le) (not_lt.mpr (sub_neg.mp h.2).le)
    simp [positive,step,pos,iff]
end HeightCrossings
end SurfaceConcordance
