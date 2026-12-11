import SurfaceConcordance.OrientedInput

/-! Convert a positive frame for the five-dimensional normal derivative
to the matrix of the full six-dimensional derivative in the same frame.
The two independent orientation changes are explicit. -/
noncomputable section
namespace SurfaceConcordance.OrientedCurve
open Geometric Raised HeightSigns Set Topology
open scoped Manifold ContDiff
set_option maxRecDepth 4096

def normalMatrix (D : PairCoord →L[ℝ] CommonSpace) : Six :=
  (LinearMap.toMatrix' (D.toLinearMap.comp split)).submatrix timeHeightSwap id

theorem signed_column (j : Fin 6) :
    signedSplit (Pi.single j 1) =
    (if j.val < 3 then (1 : ℝ) else -1) • split (Pi.single j 1) := by
  apply Prod.ext <;> funext i <;> simp [split, signedSplit, Pi.single_apply, Fin.ext_iff] <;>
    split_ifs <;> first | omega | simp_all

theorem normal_to_sheets (D : PairCoord →L[ℝ] CommonSpace) :
    LinearMap.toMatrix' (D.toLinearMap.comp signedSplit.toLinearMap) =
      sheetMatrix (normalMatrix D) := by
  ext i j
  rw [sheetMatrix, Matrix.submatrix_apply, negateSecond, Matrix.mul_diagonal,
    normalMatrix, Matrix.submatrix_apply, timeHeightSwap, Equiv.swap_apply_self,
    LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  change D (signedSplit (Pi.single j 1)) i = D (split (Pi.single j 1)) i * _
  rw [signed_column, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem normal_mul (D : PairCoord →L[ℝ] CommonSpace) (F : Six) (i j : Fin 6) :
    (normalMatrix D * F) i j = D (column F j) (timeHeightSwap i) := by
  let v : Fin 6 → ℝ := fun k => F k j
  exact congrFun (LinearMap.toMatrix'_mulVec (D.toLinearMap.comp split) v) (timeHeightSwap i)

theorem adapted_top (b : Matrix (Fin 1) (Fin 5) ℝ) (d : ℝ) (i : Fin 5) (j : Fin 6) :
    adapted b d i.castSucc j = if i.castSucc = j then 1 else 0 := by
  have left (k : Fin 5) : splitIndex k.castSucc = Sum.inl k :=
    (finSumFinEquiv : (Fin 5 ⊕ Fin 1) ≃ Fin (5+1)).symm_apply_apply (Sum.inl k)
  have right : splitIndex (Fin.last 5) = Sum.inr 0 :=
    (finSumFinEquiv : (Fin 5 ⊕ Fin 1) ≃ Fin (5+1)).symm_apply_apply (Sum.inr 0)
  induction j using Fin.lastCases with
  | last =>
    rw [adapted,Matrix.submatrix_apply,left,right,ite_eq_right (Fin.castSucc_ne_last i)]
    rfl
  | cast k =>
    rw [adapted,Matrix.submatrix_apply,left,left]
    change (1 : Matrix (Fin 5) (Fin 5) ℝ) i k = _
    simp [Matrix.one_apply]

theorem adapted_last (b : Matrix (Fin 1) (Fin 5) ℝ) (d : ℝ) (j : Fin 5) :
    adapted b d 5 j.castSucc = b 0 j := by
  have left : splitIndex j.castSucc = Sum.inl j :=
    (finSumFinEquiv : (Fin 5 ⊕ Fin 1) ≃ Fin (5+1)).symm_apply_apply (Sum.inl j)
  have right : splitIndex 5 = Sum.inr 0 := by decide
  rw [adapted,Matrix.submatrix_apply,left,right]
  rfl

theorem adapted_matrix (D : PairCoord →L[ℝ] CommonSpace) (F : Six)
    (top : ∀ i : Fin 5, ∀ j : Fin 6, D (column F j) (timeHeightSwap i.castSucc) =
      if i.castSucc = j then 1 else 0) :
    ∃ b : Matrix (Fin 1) (Fin 5) ℝ, normalMatrix D * F = adapted b (D (column F 5) 4) := by
  let b : Matrix (Fin 1) (Fin 5) ℝ := fun _ j => D (column F j.castSucc) 4
  refine ⟨b,?_⟩
  ext i j
  rw [normal_mul]
  induction i using Fin.lastCases with
  | cast k => exact (top k j).trans (adapted_top _ _ _ _).symm
  | last =>
    induction j using Fin.lastCases with
    | cast k => exact (adapted_last b _ k).symm
    | last =>
      have right : splitIndex (Fin.last 5) = Sum.inr 0 := by decide
      rw [adapted,Matrix.submatrix_apply,right]
      rfl

theorem slope_ne_zero (D : PairCoord →L[ℝ] CommonSpace) (F : Six)
    (b : Matrix (Fin 1) (Fin 5) ℝ) (d : ℝ)
    (reg : frameVolume (sheetMatrix (normalMatrix D)) ≠ 0) (pos : 0 < frameVolume F)
    (mat : normalMatrix D * F = adapted b d) : d ≠ 0 := by
  rw [frameVolume_eq,det_sheetMatrix] at reg
  rw [frameVolume_eq] at pos
  rw [← det_adapted b d, ← mat, Matrix.det_mul]
  exact mul_ne_zero reg pos.ne'

end SurfaceConcordance.OrientedCurve
