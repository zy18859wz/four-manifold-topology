import SurfaceConcordance.GlueBall
import SurfaceConcordance.ProductStatement
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! A positive parametrized closed ball in any prescribed nonempty open
subset. The ball, local extensions and Jacobian are constructed explicitly. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open Filter Metric Manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc n) X]
    [IsManifold (𝓡 n) ∞ X]

def origin (n : ℕ) : UnitDisk n := ⟨0,by simp⟩

/-- The sign is tested at the center in a positive coordinate chart.
For a nonsingular embedding it is the sign on the entire connected disk. -/
def Positive (o : OrientedAtlas n X) (e : C(UnitDisk n,X)) : Prop :=
  Function.Injective e ∧ DiskSmooth (𝓡 n) e ∧
    ∃ c ∈ o.charts, e (origin n) ∈ c.source ∧
      ∃ g : Euc n → Euc n, (∀ᶠ x in 𝓝 (origin n), g x.val = c (e x)) ∧
        0 < LinearMap.det (fderiv ℝ g 0).toLinearMap

theorem affine_deriv (v x : Euc n) (r : ℝ) :
    fderiv ℝ (fun y : Euc n => v + r • y) x = r • ContinuousLinearMap.id ℝ (Euc n) := by
  rw [fderiv_const_add]
  exact (fderiv_const_smul (𝕜:=ℝ) (x:=x) (f:=id) differentiableAt_id r).trans
    (congrArg (r • ·) fderiv_id)

theorem affine_bijective (v x : Euc n) {r : ℝ} (hr : 0 < r) :
    Function.Bijective (mfderiv (𝓡 n) (𝓡 n) (fun y : Euc n => v + r • y) x) := by
  rw [mfderiv_eq_fderiv,affine_deriv]
  exact (NormedSpace.fromTangentSpace _).symm.bijective.comp
    ((show Function.Bijective (fun y : Euc n => r • y) from
      ⟨smul_right_injective _ hr.ne',fun y => ⟨r⁻¹ • y,smul_inv_smul₀ hr.ne' _⟩⟩).comp
        (NormedSpace.fromTangentSpace _).bijective)

theorem positive_ball (o : OrientedAtlas n X) {U : Set X} (op : IsOpen U)
    {x : X} (hx : x ∈ U) :
    ∃ e : C(UnitDisk n,X), Positive o e ∧ e (origin n) = x ∧ range e ⊆ U := by
  obtain ⟨c,hc,hx'⟩ := o.covers x
  have cm := o.compatible hc
  have ht := c.map_source hx'
  have h := c.open_target.mem_nhds ht
  have hU := (c.symm.continuousAt ht).preimage_mem_nhds
    (op.mem_nhds (show c.symm (c x) ∈ U by rwa [c.left_inv hx']))
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem h hU)
  let g (y : Euc n) := c x + r • y
  have sm : ContMDiff (𝓡 n) (𝓡 n) ∞ g := by
    apply ContDiff.contMDiff
    unfold g
    fun_prop
  have use (y : UnitDisk n) : g y.val ∈ c.target ∧ c.symm (g y.val) ∈ U := by
    apply hs
    have hle : ‖y.val‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using y.property
    rw [mem_closedBall,dist_eq_norm]
    unfold g
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hle
  have smooth (z) (hz : g z ∈ c.target) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ (c.symm ∘ g) z :=
    (contMDiffAt_symm_of_mem_maximalAtlas cm hz).comp z (sm z)
  let e : C(UnitDisk n,X) := ⟨fun y => c.symm (g y.val),continuous_iff_continuousAt.mpr
    fun y => (smooth y.val (use y).1).continuousAt.comp continuous_subtype_val.continuousAt⟩
  have e0 : e (origin n) = x := by simp [e,g,origin,c.left_inv hx']
  refine ⟨e,⟨?_,?_,c,hc,e0.symm ▸ hx',g,?_,?_⟩,e0,?_⟩
  · intro y z hy
    have eq : g y.val = g z.val := c.symm.injOn (use _).1 (use _).1 hy
    exact Subtype.ext (smul_right_injective _ hr.ne' (add_left_cancel eq))
  · intro y
    have hm : c.MDifferentiable (𝓡 n) (𝓡 n) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas cm).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas cm).mdifferentiableOn (by simp)⟩
    refine ⟨BoundarylessManifold.isInteriorPoint,c.symm ∘ g,?_,?_,Eventually.of_forall fun _ => rfl⟩
    · filter_upwards [sm.continuous.continuousAt.preimage_mem_nhds
        (c.open_target.mem_nhds (use y).1)] with z hz using smooth z hz
    rw [mfderiv_comp y.val ((contMDiffAt_symm_of_mem_maximalAtlas cm
      (use y).1).mdifferentiableAt (by simp)) ((sm _).mdifferentiableAt (by simp))]
    exact (hm.symm.mfderiv_bijective (use y).1).comp (affine_bijective _ _ hr)
  · exact Eventually.of_forall fun y => (c.right_inv (use y).1).symm
  · unfold g
    rw [affine_deriv,ContinuousLinearMap.toLinearMap_smul,LinearMap.det_smul]
    change 0 < r ^ Module.finrank ℝ (Euc n) * LinearMap.det (LinearMap.id : Euc n →ₗ[ℝ] Euc n)
    rw [LinearMap.det_id,mul_one]
    exact pow_pos hr _
  · rintro _ ⟨y,rfl⟩
    exact (use y).2

end SurfaceConcordance.Sum.Glue
