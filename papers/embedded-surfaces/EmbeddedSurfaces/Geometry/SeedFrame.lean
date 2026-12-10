import EmbeddedSurfaces.Geometry.SeedMeridian

/-! A global smooth splitting of the normal differential in affine
coordinates. The order is outward level, then fourth height. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Seed.Frame
open Set Function
open scoped ContDiff
private abbrev e₁ : Space := (1,0,0)
private abbrev e₂ : Space := (0,1,0)
private abbrev e₃ : Space := (0,0,1)

def derivative (g : ℕ) (s : Space) := fderiv ℝ (level g) s

private theorem expand (D : Space →L[ℝ] ℝ) (v : Space) :
    D v = v.1 * D e₁ + v.2.1 * D e₂ + v.2.2 * D e₃ := by
  have h : v = v.1 • e₁ + v.2.1 • e₂ + v.2.2 • e₃ := by ext <;> simp
  conv_lhs => rw [h,map_add,map_add,map_smul,map_smul,map_smul]
  rfl

def gradient (g : ℕ) (s : Space) : Space :=
  (derivative g s e₁,derivative g s e₂,derivative g s e₃)

theorem gradient_smooth (g : ℕ) : ContDiff ℝ ∞ (gradient g) := by
  have h := (level_smooth g).fderiv_right (m := ∞) (by simp)
  exact (h.clm_apply contDiff_const).prodMk ((h.clm_apply contDiff_const).prodMk (h.clm_apply contDiff_const))

def square (g : ℕ) (s : Space) := derivative g s (gradient g s)

theorem square_positive {g : ℕ} (s : surface g) : 0 < square g s.val := by
  let D := derivative g s.val
  have h (v : Space) := expand D v
  have hv : square g s.val = D e₁ ^ 2 + D e₂ ^ 2 + D e₃ ^ 2 := by
    rw [square,expand]
    change D e₁ * D e₁ + D e₂ * D e₂ + D e₃ * D e₃ = _
    ring
  rw [hv]
  by_contra! hn
  obtain ⟨v,one⟩ := differential_surjective g s.val s.property 1
  change D v = 1 at one
  have z₁ : D e₁ = 0 := by nlinarith [sq_nonneg (D e₂),sq_nonneg (D e₃),sq_nonneg (D e₁)]
  have z₂ : D e₂ = 0 := by nlinarith [sq_nonneg (D e₃),sq_nonneg (D e₂)]
  have z₃ : D e₃ = 0 := by nlinarith [sq_nonneg (D e₂),sq_nonneg (D e₃)]
  simpa [h v,z₁,z₂,z₃] using one

def outward (g : ℕ) (v : Space) := (square g v)⁻¹ • gradient g v

theorem outward_smooth {g : ℕ} (s : surface g) : ContDiffAt ℝ ∞ (outward g) s.val := by
  have h := (level_smooth g).fderiv_right (m := ∞) (by simp)
  have hs : ContDiff ℝ ∞ (square g) := h.clm_apply (gradient_smooth g)
  exact (hs.contDiffAt.inv (square_positive s).ne').smul (gradient_smooth g).contDiffAt

@[simp] theorem outward_unit {g : ℕ} (s : surface g) : derivative g s.val (outward g s.val) = 1 := by
  rw [outward,map_smul]
  exact inv_mul_cancel₀ (square_positive s).ne'

/-- Projection from the ambient tangent coordinates to the normal plane. -/
def projection (g : ℕ) (s : surface g) : (Space × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (derivative g s.val).prodMap (ContinuousLinearMap.id ℝ ℝ)

/-- The right inverse specifies two global transverse vectors in their marked order. -/
def lift (g : ℕ) (s : surface g) : (ℝ × ℝ) →L[ℝ] (Space × ℝ) :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (outward g s.val)).prodMap (ContinuousLinearMap.id ℝ ℝ)

theorem normal_frame (g : ℕ) (s : surface g) (v : ℝ × ℝ) : projection g s (lift g s v) = v := by
  apply Prod.ext
  · change derivative g s.val (v.1 • outward g s.val) = _
    rw [map_smul,outward_unit,smul_eq_mul,mul_one]
  · rfl

/-- The kernel is the tangent space to the two defining equations.
Every ambient vector has a unique decomposition along this kernel and
the two explicit smooth transverse fields. -/
theorem split (g : ℕ) (s : surface g) (w : Space × ℝ) :
    ∃! v : ℝ × ℝ, w - lift g s v ∈ (projection g s).ker := by
  refine ⟨projection g s w,?_,fun v hv => ?_⟩
  · change projection g s (w - lift g s (projection g s w)) = 0
    rw [map_sub,normal_frame,sub_self]
  · change projection g s (w - lift g s v) = 0 at hv
    rw [map_sub,normal_frame,sub_eq_zero] at hv; exact hv.symm

end EmbeddedSurfaces.Geometry.Seed.Frame
