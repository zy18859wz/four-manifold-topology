import EmbeddedSurfaces.Geometry.SeedLevelOrbitField
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Analysis.ODE.ExistUnique

/-! Global smooth integral trajectories for the tangent field. -/
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold NNReal
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit
variable {g : ℕ} (D : Data g)

private theorem bounded_const {Y : Type} [NormedAddCommGroup Y] {f : Space → Y}
    (hf : Continuous f) (hc : HasCompactSupport f) : ∃ C : ℝ≥0, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨R,pos,hR⟩ := (hc.isCompact_range hf).isBounded.exists_pos_norm_le
  exact ⟨⟨R,pos.le⟩,fun x => hR _ ⟨x,rfl⟩⟩

private theorem lipschitz : ∃ K, LipschitzWith K (field D) := by
  have h := smooth_field D
  obtain ⟨K,hK⟩ := bounded_const (h.continuous_fderiv (by simp)) ((supported_field D).fderiv (𝕜:=ℝ))
  exact ⟨K,lipschitzWith_of_nnNorm_fderiv_le (h.differentiable (by simp)) (fun x => hK x)⟩

private abbrev vf (x : Space) : TangentSpace 𝓘(ℝ,Space) x := field D x

private theorem smooth_vf : ContMDiff 𝓘(ℝ,Space) (𝓘(ℝ,Space)).tangent 1
    (fun x => (⟨x,vf D x⟩ : TangentBundle 𝓘(ℝ,Space) Space)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr ((smooth_field D).of_le (by simp))

private theorem exists_trajectory (x : Space) :
    ∃ u : ℝ → Space, u 0=x ∧ IsMIntegralCurve (I:=𝓘(ℝ,Space)) u (vf D) := by
  obtain ⟨K,hK⟩ := lipschitz D
  obtain ⟨L,hL⟩ := bounded_const (smooth_field D).continuous (supported_field D)
  apply exists_isMIntegralCurve_of_isMIntegralCurveOn (smooth_vf D) (ε:=1) zero_lt_one _ x
  intro y
  let o : Icc (-1:ℝ) 1 := ⟨0,by constructor <;> norm_num⟩
  have pic : IsPicardLindelof (fun (_:ℝ) => field D) o y L 0 L K :=
    ⟨fun _ _ => hK.lipschitzOnWith,fun _ _ => continuousOn_const,fun _ _ p _ => hL p,by simp [o]⟩
  obtain ⟨u,h0,hu⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨u,h0,fun t ht => ?_⟩
  apply HasMFDerivAt.hasMFDerivWithinAt
  apply hasMFDerivAt_iff_hasFDerivAt.mpr
  exact hasDerivAt_iff_hasFDerivAt.mp ((hu t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))

def trajectory (x : Space) : ℝ → Space := (exists_trajectory D x).choose

@[simp] theorem initial (x : Space) : trajectory D x 0=x := (exists_trajectory D x).choose_spec.1

private theorem integral (x : Space) : IsMIntegralCurve (I:=𝓘(ℝ,Space)) (trajectory D x) (vf D) :=
  (exists_trajectory D x).choose_spec.2

theorem trajectory_derivative (x : Space) (t : ℝ) : HasDerivAt (trajectory D x) (field D (trajectory D x t)) t :=
  hasDerivAt_iff_hasFDerivAt.mpr (hasMFDerivAt_iff_hasFDerivAt.mp (integral D x t))

theorem smooth_trajectory (x : Space) : ContDiff ℝ ∞ (trajectory D x) := by
  have diff := fun t => (trajectory_derivative D x t).differentiableAt
  have eqn : deriv (trajectory D x)=field D ∘ trajectory D x := funext (fun t => (trajectory_derivative D x t).deriv)
  apply contDiff_infty.mpr
  intro n; induction n with
  | zero => exact contDiff_zero.mpr (Differentiable.continuous diff)
  | succ n hn =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,eqn]
    exact ⟨diff,by simp,((smooth_field D).of_le (by simp)).comp hn⟩

/-- The two defining functions are separately constant on every ambient
trajectory, since their differentials annihilate the field everywhere. -/
theorem conserved (x : Space) (t : ℝ) : D.pair (trajectory D x t)=D.pair x := by
  have van (v : ℝ) : HasDerivAt (D.pair ∘ trajectory D x) 0 v := by
    have e := ((D.smooth_pair.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt v (trajectory_derivative D x v)
    rwa [field_tangent] at e
  simpa [Function.comp_def] using is_const_of_deriv_eq_zero (fun v => (van v).differentiableAt) (fun v => (van v).deriv) t 0

def orbit (p : D.Curve) : C(ℝ,D.Curve) :=
  ⟨fun t => ⟨trajectory D p.val t,(conserved D p.val t).trans p.property⟩,
    (smooth_trajectory D p.val).continuous.subtype_mk _⟩

theorem add_time (x : Space) (t u : ℝ) : trajectory D (trajectory D x t) u = trajectory D x (u+t) := by
  apply congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (I:=𝓘(ℝ,Space)) (t₀:=0)
    (smooth_vf D) (integral D _) ((integral D x).comp_add t) _) u
  simp

theorem periodic_of_return (p : D.Curve) {a b : ℝ} (same : orbit D p a = orbit D p b) :
    Periodic (orbit D p) (a-b) := by
  have rep := (integral D p.val).periodic_of_eq (smooth_vf D) (congrArg Subtype.val same)
  exact fun t => Subtype.ext (rep t)
end EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit.smooth_trajectory
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit.conserved
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit.add_time
