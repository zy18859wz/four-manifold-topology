import SurfaceConcordance.FreeFactorRing
import SurfaceConcordance.FreeFactorBalanced
import Mathlib.RepresentationTheory.Induced

/-! The module restriction in Section 6.2, for arbitrary coefficient rings.
The input is mathlib's induced representation for K ≤ Γ. The output is the
direct sum of copies of R[H] ⊗[R] B indexed by H\\Γ/K. The explicit map in
the paper appears in restriction_generator in the inverse direction. -/
noncomputable section
namespace SurfaceConcordance.FreeFactorAction
open Finsupp TensorProduct Representation
open scoped MonoidAlgebra
variable {Γ : Type*} [Group Γ] (H K : Subgroup Γ)
  {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
  (sep : Separated H K) (ρ : Representation R K B)

/-- x ⊗ b in the ordinary left-module convention of the paper. Mathlib
uses right multiplication by the inverse on the group index in IndV. -/
def inducedTensor (x : Γ) : B →ₗ[R] IndV K.subtype ρ := IndV.mk K.subtype ρ x⁻¹

theorem inducedTensor_balanced (x : Γ) (k : K) (b : B) :
    inducedTensor K ρ (x * k) b = inducedTensor K ρ x (ρ k b) := by
  have e := Coinvariants.mk_inv_tmul
    (show Representation R K R[Γ] from (leftRegular R Γ).comp K.subtype) ρ
    (MonoidAlgebra.single x⁻¹ 1) b k
  simpa only [inducedTensor,IndV.mk,LinearMap.comp_apply,TensorProduct.mk_apply,
    MonoidHom.comp_apply,Subgroup.subtype_apply,Subgroup.coe_inv,leftRegular,
    ofMulAction_single,smul_eq_mul,mul_inv_rev] using e

theorem inducedTensor_action (a x : Γ) (b : B) :
    ind K.subtype ρ a (inducedTensor K ρ x b) = inducedTensor K ρ (a * x) b := by
  rw [inducedTensor,ind_mk,inducedTensor,mul_inv_rev]

def expandInduced : IndV K.subtype ρ →ₗ[R] Copies H K B :=
  Coinvariants.lift _ (linearExtension (normalForm H K sep ρ))
    (linearExtension_invariant K ρ _ (normalForm_balanced H K sep ρ))

theorem expandInduced_tensor (x : Γ) (b : B) :
    expandInduced H K sep ρ (inducedTensor K ρ x b) = normalForm H K sep ρ x b := by
  change linearExtension (normalForm H K sep ρ) (MonoidAlgebra.single x⁻¹ (1:R) ⊗ₜ[R] b) = _
  rw [linearExtension_single,inv_inv]

theorem inducedTensor_ext {V : Type*} [AddCommGroup V] [Module R V]
    {a b : IndV K.subtype ρ →ₗ[R] V}
    (e : ∀ (x : Γ) (y : B), a (inducedTensor K ρ x y) = b (inducedTensor K ρ x y)) :
    a = b := by
  apply IndV.hom_ext
  intro x
  apply LinearMap.ext
  intro y
  have h := e x⁻¹ y
  rw [inducedTensor,inv_inv] at h
  exact h

/-- Equivalence with the double finitely supported coefficient family. -/
def inducedCopiesEquiv : IndV K.subtype ρ ≃ₗ[R] Copies H K B :=
  LinearEquiv.ofLinearMap (expandInduced H K sep ρ) (fromCopies H K (inducedTensor K ρ))
    (by
      apply on_copies_ext H K (R:=R) (B:=B)
      intro d h b
      rw [LinearMap.comp_apply,fromCopies_single,expandInduced_tensor,normalForm_basic]
      rfl)
    (by
      apply inducedTensor_ext K ρ
      intro x b
      rw [LinearMap.comp_apply,expandInduced_tensor,
        fromCopies_normalForm H K sep ρ _ (inducedTensor_balanced K ρ)]
      rfl)

theorem inducedCopiesEquiv_tensor (x : Γ) (b : B) :
    inducedCopiesEquiv H K sep ρ (inducedTensor K ρ x b) = normalForm H K sep ρ x b :=
  expandInduced_tensor H K sep ρ x b

/-- Restriction of the actual induced representation along H ↪ Γ. -/
abbrev restrictedInd : Representation R H (IndV K.subtype ρ) := (ind K.subtype ρ).comp H.subtype

theorem inducedCopiesEquiv_comm (a : H) (z : IndV K.subtype ρ) :
    inducedCopiesEquiv H K sep ρ (restrictedInd H K ρ a z) =
      regularCopies H K R B a (inducedCopiesEquiv H K sep ρ z) := by
  let L := (inducedCopiesEquiv H K sep ρ).toLinearMap
  have le : L ∘ₗ restrictedInd H K ρ a = regularCopies H K R B a ∘ₗ L := by
    apply inducedTensor_ext K ρ
    intro x b
    change inducedCopiesEquiv H K sep ρ (ind K.subtype ρ a (inducedTensor K ρ x b)) =
      regularCopies H K R B a (inducedCopiesEquiv H K sep ρ (inducedTensor K ρ x b))
    rw [inducedTensor_action,inducedCopiesEquiv_tensor,inducedCopiesEquiv_tensor,
      normalForm_equivariant]
  exact LinearMap.congr_fun le z

def restrictionEquiv : IndV K.subtype ρ ≃ₗ[R] TensorCopies H K R B :=
  (inducedCopiesEquiv H K sep ρ).trans (tensorCopiesEquiv H K R B)

theorem restriction_comm (a : H) (z : IndV K.subtype ρ) :
    restrictionEquiv H K sep ρ (restrictedInd H K ρ a z) =
      tensorAction H K R B a (restrictionEquiv H K sep ρ z) := by
  rw [restrictionEquiv,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    inducedCopiesEquiv_comm,tensorCopies_equivariant]

/-- The restriction isomorphism over the full group ring of H. -/
def restriction (sep : Separated H K) (ρ : Representation R K B) :=
  overGroupRing (R:=R) (G:=H) (B:=IndV K.subtype ρ) (V:=TensorCopies H K R B)
    (restrictedInd H K ρ) (tensorAction H K R B) (restrictionEquiv H K sep ρ) (restriction_comm H K sep ρ)

theorem restriction_generator (d : Reps H K) (h : H) (b : B) :
    (tensorAction H K R B).asModuleEquiv
      (restriction H K sep ρ ((restrictedInd H K ρ).asModuleEquiv.symm
        (inducedTensor K ρ ((h:Γ) * d.out) b))) =
      single d (MonoidAlgebra.single h (1:R) ⊗ₜ[R] b) := by
  change restrictionEquiv H K sep ρ (inducedTensor K ρ ((h:Γ) * d.out) b) = _
  rw [restrictionEquiv,LinearEquiv.trans_apply,
    inducedCopiesEquiv_tensor,normalForm_basic,tensorCopiesEquiv_single]

/-- The direction used in the manuscript sends the d-summand generator
h ⊗ b to h d.out ⊗ b. -/
theorem restriction_inverse_generator (d : Reps H K) (h : H) (b : B) :
    (restriction H K sep ρ).symm
      ((tensorAction H K R B).asModuleEquiv.symm
        (single d (MonoidAlgebra.single h (1:R) ⊗ₜ[R] b))) =
      (restrictedInd H K ρ).asModuleEquiv.symm (inducedTensor K ρ ((h:Γ) * d.out) b) := by
  apply (restriction H K sep ρ).injective
  rw [LinearEquiv.apply_symm_apply]
  apply (tensorAction H K R B).asModuleEquiv.injective
  rw [LinearEquiv.apply_symm_apply,restriction_generator]

/-- In a free product Γ, restrict from Γ to the image of an arbitrary subgroup
L of the original factor i. The induced module comes from a different factor j.
No hypothesis is needed on either factor group or on the action on B. -/
def freeFactorRestriction {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    {i j : ι} (ne : j ≠ i) (L : Subgroup (G i)) (τ : Representation R (factor G j) B) :=
  restriction _ _ (separated_factors G ne L) τ

end SurfaceConcordance.FreeFactorAction
