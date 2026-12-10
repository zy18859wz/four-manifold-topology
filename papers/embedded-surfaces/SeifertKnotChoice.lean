import ActualRigidSphere
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The volume argument of Proposition 15.3(ii) and its Seifert-matrix
calculation. The group and the Laurent module are those of actual knots.
The hyperbolic predicate, volume and Seifert-matrix assignment are inputs. -/
noncomputable section
open Function Matrix Set OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.KnotChoice
local notation "Λ" => LaurentPolynomial ℤ

def matrix {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) Λ :=
  fun i j=>LaurentPolynomial.T 1 * (V i j : Λ) - (V j i : Λ)

abbrev Presented {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) := (Fin n→Λ) ⧸ (matrix V).mulVecLin.range

theorem trivial_of_det {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (unit : IsUnit (matrix V).det) :
    Subsingleton (Presented V) := by
  let A:=matrix V
  have surj : Surjective A.mulVec := Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨A⁻¹,Matrix.mul_nonsing_inv _ unit⟩
  have eqn : A.mulVecLin.range=⊤:=LinearMap.range_eq_top.mpr surj
  exact Submodule.Quotient.subsingleton_iff.mpr eqn

/-- The actual knot, its oriented positive cover and its group basepoint.
The two round orientations are fixed for the whole supply. -/
structure Covered (o₁ : Orientation 1 (StandardSphere 1)) (o₃ : Orientation 3 (StandardSphere 3)) where
  knot : ClassicalKnot
  base : OpenComplement knot.val
  cover : MeridianCover knot.val o₁ o₃

variable {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
abbrev Covered.group (J : Covered o₁ o₃) := Loops (OpenComplement J.knot.val) J.base

/-- With a Seifert presentation for each member of the supply, knots
with unit Alexander determinant and unbounded hyperbolic volume yield
fresh zero-module knots outside any specified finite list of hyperbolic
knot groups. All comparisons of groups forget their meridian markings. -/
theorem volume_sequence (hyperbolic : ClassicalKnot→Prop) (vol : ClassicalKnot→ℝ)
    (rank : Covered o₁ o₃→ℕ) (V : ∀ J, Matrix (Fin (rank J)) (Fin (rank J)) ℤ)
    (presentation : ∀ J,Nonempty (J.cover.AlexanderModule ≃ₗ[Λ] Presented (V J)))
    (abundant : ∀ h:ℝ,∃ J : Covered o₁ o₃,hyperbolic J.knot ∧ h<vol J.knot ∧ IsUnit (matrix (V J)).det)
    (rigid : ∀ A B : Covered o₁ o₃,hyperbolic A.knot → hyperbolic B.knot →
      Nonempty (A.group ≃* B.group) → vol A.knot=vol B.knot)
    (forbidden : List (Covered o₁ o₃)) (hyper : ∀ A∈forbidden,hyperbolic A.knot) :
    ∃ J : ℕ→Covered o₁ o₃,(∀ i,hyperbolic (J i).knot ∧ Subsingleton (J i).cover.AlexanderModule) ∧
      StrictMono (fun i=>vol (J i).knot) ∧
      (∀ i j,i≠j → ¬Nonempty ((J i).group ≃* (J j).group)) ∧
      ∀ i A,A∈forbidden → ¬Nonempty ((J i).group ≃* A.group) := by
  classical
  choose next hyp large unit using abundant
  obtain ⟨bound,hbound⟩ : ∃ v:ℝ,∀ A∈forbidden,vol A.knot≤v := by
    induction forbidden with
    | nil => exact ⟨0,by simp⟩
    | cons A L ih =>
      obtain ⟨v,hv⟩:=ih (fun A h=>hyper A (by simp [h]))
      refine ⟨max (vol A.knot) v,?_⟩
      intro B h; rcases List.mem_cons.mp h with rfl|h
      · exact le_max_left .. 
      · exact (hv B h).trans (le_max_right ..)
  let J : ℕ→Covered o₁ o₃:=Nat.rec (next bound) (fun _ prev=>next (vol prev.knot))
  have member (i) : hyperbolic (J i).knot ∧ IsUnit (matrix (V (J i))).det := by
    cases i with
    | zero => exact ⟨hyp _,unit _⟩
    | succ i => exact ⟨hyp _,unit _⟩
  have monotone : StrictMono (fun i=>vol (J i).knot) := strictMono_nat_of_lt_succ (fun i=>large (vol (J i).knot))
  refine ⟨J,fun i=>⟨(member i).1,?_⟩,monotone,fun i j ne eqn=>ne (monotone.injective (rigid _ _ (member i).1 (member j).1 eqn)),?_⟩
  · letI:=trivial_of_det _ (member i).2
    exact (presentation (J i)).some.injective.subsingleton
  · intro i A ha iso
    have h : vol A.knot<vol (J i).knot := (lt_of_le_of_lt (hbound A ha) (large bound)).trans_le (monotone.monotone (Nat.zero_le i))
    exact h.ne (rigid _ _ (member i).1 (hyper A ha) iso).symm
end EmbeddedSurfaces.Geometry.KnotChoice
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.trivial_of_det
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.volume_sequence
