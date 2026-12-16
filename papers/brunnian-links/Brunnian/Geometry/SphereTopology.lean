module

public import Brunnian.Geometry.PuncturedSphere
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open Set Module NormedSpace
open scoped unitInterval

/-!
# Simple connectivity of the coordinate spheres

A differentiable path in the ambient vector space spans a cone of Hausdorff
dimension at most two. When the vector space has dimension at least three,
radial projection of that path therefore misses some point of the unit
sphere. Stereographic projection contracts a loop missing a point. A smooth
approximation corrected affinely at the endpoints lets us apply this to any
continuous loop while keeping its basepoint fixed.
-/

@[expose] public section
noncomputable section
namespace Brunnian.SphereTopology

section MetricSphere

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "S" => Metric.sphere (0 : E) 1

/-- Approximate a continuous loop in the ambient vector space, keeping both
endpoint values. The strict unit error permits radial interpolation. -/
private lemma close_loop (x : S) (p : Path x x) :
    ∃ a : ℝ → E, Differentiable ℝ a ∧ a 0 = x.val ∧ a 1 = x.val ∧
      ∀ t : I, ‖a t.val - (p t).val‖ < 1 := by
  let f : ℝ → E := fun t => (p.extend t).val
  have hf : Continuous f := continuous_subtype_val.comp p.continuous_extend
  obtain ⟨g, hg, close, _⟩ := hf.exists_contDiff_approx 1
    (ε := fun _ => (1/4 : ℝ)) continuous_const (fun _ => by norm_num)
  have dg : Differentiable ℝ g := hg.differentiable (by simp)
  have e₀ : ‖x.val - g 0‖ < 1/4 := by
    simpa [f, dist_comm, ← dist_eq_norm] using close 0
  have e₁ : ‖x.val - g 1‖ < 1/4 := by
    simpa [f, dist_comm, ← dist_eq_norm] using close 1
  let a : ℝ → E := fun t => g t + (1-t) • (x.val - g 0) + t • (x.val - g 1)
  refine ⟨a, by unfold a; fun_prop, by simp [a], by simp [a], ?_⟩
  intro t
  have e : ‖g t.val - (p t).val‖ < 1/4 := by
    simpa only [f, Path.extend_extends', dist_eq_norm] using close t.val
  have ht : 0 ≤ t.val := t.property.1
  have ht' : 0 ≤ 1 - t.val := sub_nonneg.mpr t.property.2
  change ‖g t.val + (1-t.val) • (x.val - g 0) + t.val • (x.val - g 1) - (p t).val‖ < 1
  rw [add_sub_right_comm, add_sub_right_comm]
  apply lt_of_le_of_lt (norm_add_le _ _)
  apply lt_of_le_of_lt (add_le_add_left (norm_add_le _ _) _)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht',
    abs_of_nonneg ht]
  linarith [mul_le_mul_of_nonneg_left e₀.le ht', mul_le_mul_of_nonneg_left e₁.le ht]

/-- A differentiable curve in dimension at least three cannot span every ray. -/
private lemma missing_direction (a : ℝ → E) (ha : Differentiable ℝ a)
    (h : 2 < finrank ℝ E) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ t, NormedSpace.normalize (a t) ≠ v := by
  let f : ℝ × ℝ → E := fun z => z.2 • a z.1
  have df : Differentiable ℝ f := by unfold f; fun_prop
  have hd : finrank ℝ (ℝ × ℝ) < finrank ℝ E := by simpa [finrank_prod] using h
  obtain ⟨w, hw⟩ := (df.dense_compl_range_of_finrank_lt_finrank hd).nonempty
  have hn : w ≠ 0 := by
    rintro rfl
    exact hw ⟨(0,0), by simp [f]⟩
  refine ⟨NormedSpace.normalize w, norm_normalize hn, ?_⟩
  intro t ht
  apply hw
  refine ⟨(t, ‖w‖ * ‖a t‖⁻¹), ?_⟩
  change (‖w‖ * ‖a t‖⁻¹) • a t = w
  rw [mul_smul]
  change ‖w‖ • NormedSpace.normalize (a t) = w
  rw [ht, norm_smul_normalize]

/-- A loop in a punctured sphere contracts by stereographic projection. -/
private lemma contract_missed (x : S) (p : Path x x)
    (v : E) (hv : ‖v‖ = 1) (miss : ∀ t, (p t).val ≠ v) :
    p.Homotopic (Path.refl x) := by
  have hs : IsSimplyConnected (stereographic hv).source := by
    have ht : SimplyConnectedSpace ↥(stereographic hv).target := by
      rw [stereographic_target]
      exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
    exact (stereographic hv).toHomeomorphSourceTarget.toHomotopyEquiv.simplyConnectedSpace
  have incl (t : I) : p t ∈ (stereographic hv).source := by
    rw [stereographic_source]
    exact fun eq => miss t (congrArg Subtype.val (mem_singleton_iff.mp eq))
  obtain ⟨H, _⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hs).2 x p incl
  exact ⟨H⟩

/-- The normalized straight-line interpolation is a based path homotopy.
A path differing by strictly less than one from a unit vector cannot meet
zero during this interpolation. -/
private lemma radial_homotopy (x : S) (p : Path x x) (a : ℝ → E)
    (ha : Continuous a) (h₀ : a 0 = x.val) (h₁ : a 1 = x.val)
    (he : ∀ t : I, ‖a t.val - (p t).val‖ < 1) :
    ∃ q : Path x x, p.Homotopic q ∧ ∀ t : I, (q t).val = NormedSpace.normalize (a t.val) := by
  let b : I × I → E := fun z =>
    (p z.2).val + z.1.val • (a z.2.val - (p z.2).val)
  have cb : Continuous b := by unfold b; fun_prop
  have hn (z : I × I) : b z ≠ 0 := by
    intro hz
    have h : ‖z.1.val • (a z.2.val - (p z.2).val)‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg z.1.property.1]
      apply lt_of_le_of_lt _ (he z.2)
      exact mul_le_of_le_one_left (norm_nonneg _) z.1.property.2
    have e : (p z.2).val = -(z.1.val • (a z.2.val - (p z.2).val)) :=
      eq_neg_of_add_eq_zero_left hz
    rw [← norm_neg, ← e] at h
    simp at h
  let F : I × I → S := fun z =>
    ⟨NormedSpace.normalize (b z), by simp [norm_normalize (hn z)]⟩
  have cF : Continuous F := by
    exact Continuous.subtype_mk
      ((cb.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (hn z))).smul cb) _
  have start (t : I) : F (0,t) = p t := by
    apply Subtype.ext
    simp [F, b, normalize_eq_self_of_norm_eq_one]
  have left (u : I) : F (u,0) = x := by
    apply Subtype.ext
    simp [F, b, h₀, normalize_eq_self_of_norm_eq_one]
  have right (u : I) : F (u,1) = x := by
    apply Subtype.ext
    simp [F, b, h₁, normalize_eq_self_of_norm_eq_one]
  let q : Path x x := {
    toFun t := F (1,t)
    continuous_toFun := cF.comp (continuous_const.prodMk continuous_id)
    source' := left 1
    target' := right 1
  }
  refine ⟨q, ⟨{
    toFun := F
    continuous_toFun := cF
    map_zero_left := start
    map_one_left := fun _ => rfl
    prop' := ?_
  }⟩, ?_⟩
  · intro t u hu
    rcases (show u = 0 ∨ u = 1 by simpa using hu) with rfl | rfl
    · exact (left t).trans p.source.symm
    · exact (right t).trans p.target.symm
  · intro t
    change NormedSpace.normalize (b (1,t)) = _
    simp [b]

/-- Unit spheres in a real inner product space of finite rank at least
three are simply connected. -/
theorem metric_sphere_simply_connected (h : 2 < finrank ℝ E) :
    SimplyConnectedSpace S := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  have hr : 1 < Module.rank ℝ E := one_lt_rank_of_one_lt_finrank (by omega)
  refine ⟨isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hr 0 (by norm_num)), ?_⟩
  intro x p
  obtain ⟨a, da, a₀, a₁, close⟩ := close_loop x p
  obtain ⟨q, hpq, hq⟩ := radial_homotopy x p a da.continuous a₀ a₁ close
  obtain ⟨v, hv, miss⟩ := missing_direction a da h
  exact hpq.trans (contract_missed x q v hv (fun t => by rw [hq]; exact miss _))

end MetricSphere

section CoordinateSphere

open SphericalCharts

/-- Give the supporting coordinate plane the Euclidean inner product. -/
private def space (m : ℕ) : Submodule ℝ E where
  carrier := {y | euclid.symm y ∈ plane m}
  zero_mem' := by
    change euclid.symm 0 ∈ plane m
    rw [map_zero]
    exact fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [map_add, Pi.add_apply, hx i hi, hy i hi, zero_add]
  smul_mem' := by
    intro c x hx i hi
    rw [map_smul, Pi.smul_apply, hx i hi, smul_zero]

/-- The projection onto the first three coordinates is surjective. -/
private lemma space_rank (n : ℕ) (hn : 2 ≤ n) : 2 < finrank ℝ (space (n+1)) := by
  let proj : space (n+1) →ₗ[ℝ] (Fin 3 → ℝ) := {
    toFun y i := (euclid.symm y.val) (i.castLE (by decide : 3 ≤ 10))
    map_add' x y := by ext i; simp
    map_smul' c y := by ext i; simp
  }
  have surj : Function.Surjective proj := by
    intro x
    let y : V := fun j => if h : j.val < 3 then x ⟨j.val, h⟩ else 0
    have hy : euclid y ∈ space (n+1) := by
      change euclid.symm (euclid y) ∈ plane (n+1)
      rw [ContinuousLinearEquiv.symm_apply_apply]
      intro i hi
      exact dite_eq_right (by omega)
    refine ⟨⟨euclid y, hy⟩, ?_⟩
    ext i
    change (euclid.symm (euclid y)) (i.castLE (by decide : 3 ≤ 10)) = x i
    simp [y]
  have h := LinearMap.finrank_le_finrank_of_surjective surj
  simp at h
  omega

/-- The coordinate sphere and this subspace's metric unit sphere agree
under the change of ambient norms used by the project. -/
private def sphere_homeomorph (n : ℕ) :
    ↥(sphere n) ≃ₜ ↥(Metric.sphere (0 : space (n+1)) 1) where
  toFun x := ⟨⟨euclid x.val, by
    change euclid.symm (euclid x.val) ∈ plane (n+1)
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact x.property.1⟩, by
      rw [Metric.mem_sphere, dist_zero_right]
      exact norm_sphere x.property⟩
  invFun y := ⟨euclid.symm y.val.val, by
    have h : euclid.symm y.val.val ∈ plane (n+1) := y.val.property
    refine ⟨h, ?_⟩
    rw [← norm_plane h, ContinuousLinearEquiv.apply_symm_apply]
    change ‖y.val‖ ^ 2 = 1
    simp⟩
  left_inv x := by
    apply Subtype.ext
    exact euclid.symm_apply_apply _
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact euclid.apply_symm_apply _
  continuous_toFun := by
    exact Continuous.subtype_mk
      (Continuous.subtype_mk (euclid.continuous.comp continuous_subtype_val) _) _
  continuous_invFun := by
    exact Continuous.subtype_mk
      (euclid.symm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)) _

/-- This includes the dimensions two, three and four occurring in the paper.
The coordinate definition saturates at nine, so for larger indices this is
still a statement about the nine-sphere in ten-space. -/
theorem sphere_simply_connected (n : ℕ) (hn : 2 ≤ n) :
    SimplyConnectedSpace ↥(sphere n) := by
  have := metric_sphere_simply_connected (space_rank n hn)
  exact (sphere_homeomorph n).toHomotopyEquiv.simplyConnectedSpace

theorem sphere_two : SimplyConnectedSpace ↥(sphere 2) :=
  sphere_simply_connected 2 (by decide)

theorem sphere_three : SimplyConnectedSpace ↥(sphere 3) :=
  sphere_simply_connected 3 (by decide)

theorem sphere_four : SimplyConnectedSpace ↥(sphere 4) :=
  sphere_simply_connected 4 (by decide)

end CoordinateSphere
end Brunnian.SphereTopology
