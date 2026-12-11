import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.NormNum

/-! The pointwise oriented linear algebra in the proof of Proposition 3.2.
Rows are target coordinates, columns are source basis vectors. -/
noncomputable section
namespace SurfaceConcordance.HeightSigns
open Matrix
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
abbrev Six := Matrix (Fin 6) (Fin 6) ℝ

/-- The first three columns belong to the first sheet. The final three
columns are the negatives of the second sheet in the difference derivative. -/
def negateSecond : Six := diagonal (fun i => if i.val < 3 then (1:ℝ) else -1)
def timeHeightSwap : Equiv.Perm (Fin 6) := Equiv.swap 4 5
/-- For M with rows in spatial,time,height order and columns representing
the difference derivative, this gives the columns of the two ordered sheet
maps in the indicated spatial,height,time target orientation. -/
def sheetMatrix (M : Six) : Six := (M * negateSecond).submatrix timeHeightSwap id

theorem det_negateSecond : det negateSecond = -1 := by
  rw [negateSecond,det_diagonal]
  norm_num [Fin.prod_univ_succ]

theorem det_sheetMatrix (M : Six) : det (sheetMatrix M) = det M := by
  rw [sheetMatrix,det_permute,det_mul,det_negateSecond,timeHeightSwap,
    Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 5)]
  simp

def switchSheets : Equiv.Perm (Fin 6) :=
  (Equiv.swap 0 3) * (Equiv.swap 1 4) * (Equiv.swap 2 5)
theorem switchSheets_apply (i : Fin 6) : (switchSheets i).val = (i.val + 3) % 6 := by
  fin_cases i <;> decide
theorem det_switchSheets (M : Six) : (M.submatrix id switchSheets).det = -M.det := by
  rw [det_permute']
  simp [switchSheets,Equiv.Perm.sign_swap,show (0:Fin 6) ≠ 3 by decide,
    show (1:Fin 6) ≠ 4 by decide,show (2:Fin 6) ≠ 5 by decide]

/-- Express the difference derivative in an adapted frame with five lifted
normal basis vectors followed by a kernel generator. The arbitrary bottom
left entries are the height derivatives of the five chosen lifts. -/
def splitIndex : Fin 6 ≃ (Fin 5 ⊕ Fin 1) := (finSumFinEquiv : (Fin 5 ⊕ Fin 1) ≃ Fin (5+1)).symm

def adapted (a : Matrix (Fin 1) (Fin 5) ℝ) (slope : ℝ) : Six :=
  (fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 a (fun _ _ => slope : Matrix (Fin 1) (Fin 1) ℝ)).submatrix
    splitIndex splitIndex

theorem det_adapted (a : Matrix (Fin 1) (Fin 5) ℝ) (slope : ℝ) : det (adapted a slope) = slope := by
  rw [adapted,det_submatrix_equiv_self]
  let d : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ => slope)
  exact (det_fromBlocks_zero₁₂ (1 : Matrix (Fin 5) (Fin 5) ℝ) a d).trans (by rw [det_one,one_mul,det_fin_one]; rfl)

private theorem sign_right (x y : ℝ) (pos : 0 < y) : Real.sign x = Real.sign (x*y) := by
  rcases lt_trichotomy x 0 with h|h|h
  · exact (Real.sign_of_neg h).trans (Real.sign_of_neg (mul_neg_of_neg_of_pos h pos)).symm
  · simp [h]
  · exact (Real.sign_of_pos h).trans (Real.sign_of_pos (mul_pos h pos)).symm

private theorem sign_relation (r s a b : ℝ) (pos : 0 < s) (u : a = r) (v : r*s = b) : Real.sign a = Real.sign b :=
  (congrArg Real.sign u).trans ((sign_right r s pos).trans (congrArg Real.sign v))

@[irreducible] def frameVolume (m : Six) : ℝ := m.det
theorem frameVolume_eq (m : Six) : frameVolume m = m.det := by unfold frameVolume; rfl

/-- Oriented local intersection sign in an adapted positive frame. The
frame equality is an equality of real matrices, not a sign convention. -/
theorem derivative_sign (M frame : Six) (bottom : Matrix (Fin 1) (Fin 5) ℝ) (slope : ℝ)
    (pos : 0 < frameVolume frame) (coordinates : M * frame = adapted bottom slope) :
    Real.sign (det (sheetMatrix M)) = Real.sign slope := by
  have e : M.det * frame.det = slope :=
    (Matrix.det_mul M frame).symm.trans ((congrArg (fun m : Six => m.det) coordinates).trans
      (det_adapted bottom slope))
  have e' : M.det * frameVolume frame = slope := (congrArg (M.det * ·) (frameVolume_eq frame)).trans e
  exact sign_relation M.det (frameVolume frame) (sheetMatrix M).det slope pos (det_sheetMatrix M) e' 
end SurfaceConcordance.HeightSigns
