import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic.FieldSimp
/-! Radial changes of norm with a parameter. Positive homogeneity and fixed
two-sided bounds suffice; convexity of the gauge is unnecessary. -/
noncomputable section
open Topology Function Filter
namespace EmbeddedSurfaces.Topology
variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]

structure ParametrizedGauge (P E : Type*) [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  value : C(P × E,ℝ)
  lower : ∀ p v, ‖v‖ ≤ value (p,v)
  upper : ∀ p v, value (p,v) ≤ 2*‖v‖
  positive_smul : ∀ p v r, 0 ≤ r → value (p,r • v) = r*value (p,v)

namespace ParametrizedGauge
variable (G : ParametrizedGauge P E)

@[simp] theorem at_zero (p : P) : G.value (p,0)=0 := by
  have lo := G.lower p 0
  have hi := G.upper p 0
  simpa using le_antisymm (show G.value (p,0) ≤ 0 by simpa using hi) (show 0 ≤ G.value (p,0) by simpa using lo)

def expand (p : P) (v : E) : E := (G.value (p,v)/‖v‖) • v
def shrink (p : P) (v : E) : E := (‖v‖/G.value (p,v)) • v

theorem norm_expand (p : P) (v : E) : ‖G.expand p v‖ = G.value (p,v) := by
  by_cases h : v=0
  · subst v; simp [expand]
  · rw [expand,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ((norm_nonneg _).trans (G.lower p v))
      (norm_nonneg _)),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

private theorem val_pos (p : P) {v : E} (h : v ≠ 0) : 0 < G.value (p,v) :=
  (norm_pos_iff.mpr h).trans_le (G.lower p v)

theorem val_shrink (p : P) (v : E) : G.value (p,G.shrink p v) = ‖v‖ := by
  by_cases h : v=0
  · subst v; simp [shrink]
  · rw [shrink,G.positive_smul _ _ _ (div_nonneg (norm_nonneg _) (G.val_pos p h).le),
      div_mul_cancel₀ _ (G.val_pos p h).ne']

theorem expand_shrink (p : P) (v : E) : G.expand p (G.shrink p v)=v := by
  by_cases h : v=0
  · subst v; simp [shrink,expand]
  · have hv := G.val_pos p h
    rw [expand,val_shrink,shrink,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) hv.le),smul_smul]
    have rat : ‖v‖/(‖v‖/G.value (p,v)*‖v‖)*(‖v‖/G.value (p,v)) = 1 := by
      field_simp [hv.ne',norm_ne_zero_iff.mpr h]
    rw [rat,one_smul]

theorem shrink_expand (p : P) (v : E) : G.shrink p (G.expand p v)=v := by
  by_cases h : v=0
  · subst v; simp [shrink,expand]
  · have hv := G.val_pos p h
    rw [shrink,norm_expand,expand,G.positive_smul _ _ _ (div_nonneg hv.le (norm_nonneg _)),smul_smul]
    have rat : G.value (p,v)/(G.value (p,v)/‖v‖*G.value (p,v))*(G.value (p,v)/‖v‖)=1 := by
      field_simp [hv.ne',norm_ne_zero_iff.mpr h]
    rw [rat,one_smul]

theorem continuous_expand : Continuous (fun q : P × E => G.expand q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨p,v⟩
  by_cases h : v=0
  · subst v
    change Tendsto _ (𝓝 (p,0)) (𝓝 (G.expand p 0))
    rw [show G.expand p 0=0 by simp [expand]]
    apply squeeze_zero_norm (a := fun q : P × E => 2*‖q.2‖)
    · intro q; rw [norm_expand]; exact G.upper _ _
    · have hc : Continuous (fun q : P × E => 2*‖q.2‖) := continuous_const.mul continuous_snd.norm
      simpa using hc.tendsto (p,(0:E))
  · exact (G.value.continuous.continuousAt.div continuous_snd.norm.continuousAt
      (norm_ne_zero_iff.mpr h)).smul continuous_snd.continuousAt

theorem continuous_shrink : Continuous (fun q : P × E => G.shrink q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨p,v⟩
  by_cases h : v=0
  · subst v
    change Tendsto _ (𝓝 (p,0)) (𝓝 (G.shrink p 0))
    rw [show G.shrink p 0=0 by simp [shrink]]
    apply squeeze_zero_norm (a := fun q : P × E => ‖q.2‖)
    · intro q
      rw [shrink,norm_smul,Real.norm_eq_abs,abs_of_nonneg
        (div_nonneg (norm_nonneg _) ((norm_nonneg _).trans (G.lower q.1 q.2)))]
      exact (mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (G.lower q.1 q.2)
        ((norm_nonneg _).trans (G.lower q.1 q.2))) (norm_nonneg _)).trans_eq (one_mul _)
    · simpa using continuous_snd.norm.tendsto (p,(0:E))
  · exact (continuous_snd.norm.continuousAt.div G.value.continuous.continuousAt
      (G.val_pos p h).ne').smul continuous_snd.continuousAt

/-- An ambient fiber-preserving homeomorphism whose target norm is the
source gauge. In particular it works simultaneously at all radii. -/
def equiv : P × E ≃ₜ P × E where
  toFun q := (q.1,G.expand q.1 q.2)
  invFun q := (q.1,G.shrink q.1 q.2)
  left_inv q := Prod.ext rfl (G.shrink_expand ..)
  right_inv q := Prod.ext rfl (G.expand_shrink ..)
  continuous_toFun := continuous_fst.prodMk G.continuous_expand
  continuous_invFun := continuous_fst.prodMk G.continuous_shrink

theorem expand_fixed {p : P} {v : E} (h : G.value (p,v)=‖v‖) : G.expand p v=v := by
  by_cases hv : v=0
  · subst v; simp [expand]
  · simp [expand,h,norm_ne_zero_iff.mpr hv]

end ParametrizedGauge
end EmbeddedSurfaces.Topology
