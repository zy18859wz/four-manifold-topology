import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.RealVectorSpace

/-! The real determinant of an alternating matrix is nonnegative.
On the straight segment from the identity to A−Aᵀ a vector in the kernel
has zero squared norm at every parameter strictly below one. -/
open Set Matrix
open scoped Matrix
namespace EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry

theorem real_skew_det_nonnegative {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ (V-V.transpose).det := by
  let M (t : ℝ) := (1-t) • (1 : Matrix (Fin n) (Fin n) ℝ) + t • (V-V.transpose)
  have nonsingular (t : ℝ) (before : t<1) : (M t).det≠0 := by
    intro singular
    obtain ⟨x,nonzero,kernel⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr singular
    have eqn:=congrArg (fun y=>dotProduct x y) kernel
    change x ⬝ᵥ (((1-t) • (1 : Matrix (Fin n) (Fin n) ℝ) + t • (V-V.transpose)) *ᵥ x) = x ⬝ᵥ 0 at eqn
    rw [add_mulVec,smul_mulVec,one_mulVec,smul_mulVec,sub_mulVec,dotProduct_add,
      dotProduct_smul,dotProduct_smul,dotProduct_sub,dotProduct_transpose_mulVec,
      sub_self,smul_zero,add_zero,dotProduct_zero,smul_eq_mul] at eqn
    exact nonzero (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left (sub_ne_zero.mpr before.ne')))
  let f : ℝ→ℝ := fun t=>(M t).det
  have hc : Continuous f := by
    apply Continuous.matrix_det
    unfold M
    exact ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have first : f 0=1 := by simp [f,M]
  have last : f 1=(V-V.transpose).det := by simp [f,M]
  by_contra! negative
  have hi : f 1<0 := last.trans_lt negative
  obtain ⟨t,ht,eqn⟩:=intermediate_value_Icc' (zero_le_one : (0:ℝ)≤1) hc.continuousOn
    (show (0:ℝ)∈Icc (f 1) (f 0) from ⟨hi.le,first ▸ zero_le_one⟩)
  exact nonsingular t (lt_of_le_of_ne ht.2 (fun e=>by subst t; exact hi.ne eqn)) eqn

theorem skew_det_nonnegative {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) :
    0 ≤ (V-V.transpose).det := by
  have h:=real_skew_det_nonnegative (V.map (Int.castRingHom ℝ))
  have entry : (V - V.transpose).map (Int.castRingHom ℝ) =
      V.map (Int.castRingHom ℝ) - (V.map (Int.castRingHom ℝ)).transpose := by
    ext i j; simp
  rw [←entry] at h
  have cast : (0:ℝ) ≤ ((V-V.transpose).det : ℝ) := by
    rw [Int.cast_det]; exact h
  exact_mod_cast cast
end EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry.real_skew_det_nonnegative
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry.skew_det_nonnegative
