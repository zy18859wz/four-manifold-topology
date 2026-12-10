import EmbeddedSurfaces.Geometry.SeedSmoothLevelCharts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The oriented tangent to the regular simultaneous level as a compactly
supported ambient vector field. -/
noncomputable section
open Set Function Topology
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit
private def i₁ : Space := (1,0,0)
private def i₂ : Space := (0,1,0)
private def i₃ : Space := (0,0,1)
private def det (x y : Plane) := x.1*y.2-x.2*y.1

private theorem affine (L : Space →L[ℝ] Plane) (x : Space) :
    L x=x.1 • L i₁ + x.2.1 • L i₂ + x.2.2 • L i₃ := by
  have repr : x=x.1 • i₁ + x.2.1 • i₂ + x.2.2 • i₃ := by
    ext <;> simp [i₁,i₂,i₃]
  conv_lhs => rw [repr]
  simp

private def cof (L : Space →L[ℝ] Plane) : Space :=
  (det (L i₂) (L i₃), det (L i₃) (L i₁), det (L i₁) (L i₂))

private theorem in_kernel (L : Space →L[ℝ] Plane) : L (cof L)=0 := by
  rw [affine]
  ext <;> simp [cof,det] <;> ring

private theorem minors (L : Space →L[ℝ] Plane) (u v : Space) :
    det (L u) (L v) =
      (cof L).1 * (u.2.1*v.2.2-u.2.2*v.2.1) +
      (cof L).2.1 * (u.2.2*v.1-u.1*v.2.2) +
      (cof L).2.2 * (u.1*v.2.1-u.2.1*v.1) := by
  rw [affine L u,affine L v]
  simp [cof,det]
  ring

private theorem regular (L : Space →L[ℝ] Plane) (surj : Surjective L) : cof L≠0 := by
  obtain ⟨u,hu⟩ := surj (1,0)
  obtain ⟨v,hv⟩ := surj (0,1)
  intro h
  have e := minors L u v
  rw [hu,hv,h] at e
  norm_num [det] at e

variable {g : ℕ} (D : Data g)

private def raw (x : Space) := cof (fderiv ℝ D.pair x)

private theorem smooth_raw : ContDiff ℝ ∞ (raw D) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ D.pair) := D.smooth_pair.fderiv_right (by simp)
  have c (p : Space) : ContDiff ℝ ∞ (fun x => fderiv ℝ D.pair x p) := h.clm_apply contDiff_const
  unfold raw cof det
  fun_prop

private theorem exists_bump : ∃ B : ContDiffBump (0:Space), ∀ x : D.Curve, B x.val=1 := by
  have K : IsCompact D.locus := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨R,hpos,hR⟩ := K.isBounded.exists_pos_norm_le
  let B : ContDiffBump (0:Space) := ⟨R,R+1,hpos,by linarith⟩
  exact ⟨B, fun x => B.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall,dist_zero_right] using hR x.val x.property)⟩

/-- The determinant convention uses the given order of the two level functions
and the ordinary order of the three Cartesian coordinates. -/
def field (x : Space) : Space := (exists_bump D).choose x • raw D x

theorem smooth_field : ContDiff ℝ ∞ (field D) :=
  (exists_bump D).choose.contDiff.smul (smooth_raw D)

theorem supported_field : HasCompactSupport (field D) :=
  (exists_bump D).choose.hasCompactSupport.smul_right

theorem field_tangent (x : Space) : fderiv ℝ D.pair x (field D x)=0 := by
  rw [field,map_smul,raw,in_kernel,smul_zero]

theorem field_regular (x : D.Curve) : field D x.val≠0 := by
  rw [field,(exists_bump D).choose_spec x,one_smul]
  exact regular _ (D.surjective x)

end EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit.field_regular
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit.field_tangent
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.Orbit.supported_field
