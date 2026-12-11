import SurfaceConcordance.FreeFactorLinear
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-! Identify the coefficient copies with the literal group-algebra tensor
products R[H] ⊗[R] B, including the action by left translation on R[H]. -/
noncomputable section
namespace SurfaceConcordance.FreeFactorAction
open Finsupp TensorProduct Representation
open scoped MonoidAlgebra Classical

variable {Γ : Type*} [Group Γ] (H K : Subgroup Γ)
  (R B : Type*) [CommRing R] [AddCommGroup B] [Module R B]

def regularTensor : (H →₀ B) ≃ₗ[R] R[H] ⊗[R] B :=
  (finsuppScalarLeft R B H).symm.trans (TensorProduct.congr
    (MonoidAlgebra.coeffLinearEquiv R).symm (LinearEquiv.refl R B))

theorem regularTensor_single (h : H) (b : B) :
    regularTensor H R B (single h b) = MonoidAlgebra.single h (1:R) ⊗ₜ[R] b := by
  rw [regularTensor,LinearEquiv.trans_apply,finsuppScalarLeft_symm_apply_single,congr_tmul]
  rfl

abbrev TensorCopies := Reps H K →₀ R[H] ⊗[R] B

def tensorCopiesEquiv : Copies H K B ≃ₗ[R] TensorCopies H K R B :=
  Finsupp.mapRange.linearEquiv (regularTensor H R B)

theorem tensorCopiesEquiv_single (d : Reps H K) (h : H) (b : B) :
    tensorCopiesEquiv H K R B (single d (single h b)) =
      single d (MonoidAlgebra.single h (1:R) ⊗ₜ[R] b) := by
  rw [tensorCopiesEquiv,Finsupp.mapRange.linearEquiv_apply,Finsupp.mapRange_single,regularTensor_single]

abbrev tensorAction : Representation R H (TensorCopies H K R B) :=
  ((leftRegular R H).tprod (Representation.trivial R H B)).finsupp (Reps H K)

theorem tensorCopies_equivariant (a : H) (x : Copies H K B) :
    tensorCopiesEquiv H K R B (regularCopies H K R B a x) =
      tensorAction H K R B a (tensorCopiesEquiv H K R B x) := by
  have eq : (tensorCopiesEquiv H K R B).toLinearMap ∘ₗ regularCopies H K R B a =
      tensorAction H K R B a ∘ₗ (tensorCopiesEquiv H K R B).toLinearMap := by
    apply on_copies_ext H K (B:=B) (R:=R) (V:=TensorCopies H K R B)
    intro d h b
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,shift_single,
      tensorCopiesEquiv_single,tensorAction,finsupp_single,tprod_apply,map_tmul,
      leftRegular,ofMulAction_single,smul_eq_mul,trivial_apply]
  exact LinearMap.congr_fun eq x
end SurfaceConcordance.FreeFactorAction
