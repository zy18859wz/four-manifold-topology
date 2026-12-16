module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Radial compression preserving the unit disk and its boundary

Scale the source of Mathlib's smooth parametrization of the open
ball so that the unit sphere maps onto itself.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardSphere.Normal
open Set Function Topology Metric
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ}

theorem compression_norm (hr : 0 < r) (x : E) :
    ‖OpenPartialHomeomorph.univBall (0 : E) r x‖ ^ 2 =
      r ^ 2 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) := by
  rw [OpenPartialHomeomorph.univBall,dite_eq_left hr]
  change ‖r • ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x) + (0 : E)‖ ^ 2 = _
  rw [add_zero,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,
    mul_pow,sq_abs,sq_abs,inv_pow,Real.sq_sqrt (by positivity),div_eq_mul_inv]
  ring

theorem scaled_norm (hr : 1 < r) (x : E) :
    (r ^ 2 - 1) * ‖(Real.sqrt (r ^ 2 - 1))⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h : 0 < r ^ 2 - 1 := by nlinarith
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,Real.sq_sqrt h.le,
    ← mul_assoc,mul_inv_cancel₀ h.ne',one_mul]

theorem compression_unit (hr : 1 < r) (x : E) :
    let y := OpenPartialHomeomorph.univBall (0 : E) r ((Real.sqrt (r ^ 2 - 1))⁻¹ • x)
    (y ∈ closedBall (0 : E) 1 ↔ x ∈ closedBall (0 : E) 1) ∧
    (y ∈ sphere (0 : E) 1 ↔ x ∈ sphere (0 : E) 1) := by
  have h := scaled_norm hr x
  dsimp only
  simp only [mem_closedBall,mem_sphere,dist_zero_right]
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,← sq_le_sq₀ (norm_nonneg x) zero_le_one,
      compression_norm (zero_lt_one.trans hr),one_pow,div_le_iff₀ (by positivity)]
    constructor <;> intro he <;> linarith
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← sq_eq_sq₀ (norm_nonneg x) zero_le_one,
      compression_norm (zero_lt_one.trans hr),one_pow,div_eq_iff (by positivity)]
    constructor <;> intro he <;> linarith

omit [InnerProductSpace ℝ E] in
theorem image_preserved (q : OpenPartialHomeomorph E E) {D : Set E}
    (hd : D ⊆ q.target) (h : ∀ x, q x ∈ D ↔ x ∈ D) : q '' D = D := by
  refine Subset.antisymm (mapsTo_iff_image_subset.mp (fun x hx => (h x).mpr hx)) ?_
  intro x hx
  have e := q.right_inv (hd hx)
  exact ⟨q.symm x,(h _).mp (e.symm ▸ hx),e⟩

/-- A smooth bijection onto the larger open ball carrying the unit disk
and the boundary sphere onto themselves. -/
theorem compression (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hr : 1 < r) :
    ∃ q : OpenPartialHomeomorph E E, q.source = univ ∧ q.target = ball 0 r ∧
      ContDiff ℝ ∞ q ∧ ContDiffOn ℝ ∞ q.symm q.target ∧
      q '' closedBall 0 1 = closedBall 0 1 ∧ q '' sphere 0 1 = sphere 0 1 := by
  let k := (Real.sqrt (r ^ 2 - 1))⁻¹
  have hk : 0 < k := inv_pos.mpr (Real.sqrt_pos.mpr (by nlinarith))
  let e := (LinearEquiv.smulOfNeZero ℝ E k hk.ne').toContinuousLinearEquiv
  let d : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall (0 : E) r
  let q := e.toHomeomorph.toOpenPartialHomeomorph.trans d
  have src : d.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have tgt : d.target = ball 0 r := OpenPartialHomeomorph.univBall_target _ (zero_lt_one.trans hr)
  have qs : q.source = univ := eq_univ_of_forall (fun x => ⟨trivial,src.ge trivial⟩)
  have qt : q.target = ball 0 r := by
    rw [show q.target = d.target ∩ d.symm ⁻¹' univ from rfl,preimage_univ,inter_univ,tgt]
  have sub : closedBall (0 : E) 1 ⊆ q.target := qt.ge.trans' (closedBall_subset_ball hr)
  have sd : ContDiff ℝ ∞ d := OpenPartialHomeomorph.contDiff_univBall
  have si : ContDiffOn ℝ ∞ d.symm (ball 0 r) :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm
  refine ⟨q,qs,qt,sd.comp e.contDiff,e.symm.contDiff.comp_contDiffOn (si.mono qt.le),
    image_preserved q sub (fun x => (compression_unit hr x).1),
    image_preserved q (sphere_subset_closedBall.trans sub) (fun x => (compression_unit hr x).2)⟩

end Brunnian.StandardSphere.Normal
