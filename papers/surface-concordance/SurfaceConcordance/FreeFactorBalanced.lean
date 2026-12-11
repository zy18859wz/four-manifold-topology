import SurfaceConcordance.FreeFactorLinear

/-! Extend a balanced family linearly on the ordinary tensor product.
The inverse on the group index accounts for mathlib's convention that
the induced action on coinvariants is by right multiplication by a⁻¹. -/
noncomputable section
namespace SurfaceConcordance.FreeFactorAction
open Finsupp TensorProduct Representation
open scoped MonoidAlgebra
variable {Γ : Type*} [Group Γ] {R B V : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [AddCommGroup V] [Module R V]

def linearExtension (q : Γ → B →ₗ[R] V) : R[Γ] ⊗[R] B →ₗ[R] V :=
  TensorProduct.lift ((Finsupp.lift _ _ _ (fun x => q x⁻¹)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap)

theorem linearExtension_single (q : Γ → B →ₗ[R] V) (x : Γ) (b : B) :
    linearExtension q (MonoidAlgebra.single x (1:R) ⊗ₜ[R] b) = q x⁻¹ b := by
  simp [linearExtension]

omit [Group Γ] in
theorem tensor_ext {a b : R[Γ] ⊗[R] B →ₗ[R] V}
    (e : ∀ (g : Γ) (y : B), a (MonoidAlgebra.single g (1:R) ⊗ₜ[R] y) =
      b (MonoidAlgebra.single g (1:R) ⊗ₜ[R] y)) : a = b := by
  apply TensorProduct.ext
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext_ring
  exact LinearMap.ext (e g)

theorem linearExtension_invariant (K : Subgroup Γ) (ρ : Representation R K B)
    (q : Γ → B →ₗ[R] V) (bal : ∀ (x : Γ) (k : K) (b : B), q (x * k) b = q x (ρ k b))
    (k : K) : linearExtension q ∘ₗ (Representation.tprod ((leftRegular R Γ).comp K.subtype) ρ) k =
      linearExtension q := by
  apply tensor_ext
  intro x b
  simp only [LinearMap.comp_apply,tprod_apply,map_tmul,MonoidHom.comp_apply,
    leftRegular,ofMulAction_single,Subgroup.subtype_apply,smul_eq_mul,linearExtension_single,
    mul_inv_rev]
  rw [← Subgroup.coe_inv,bal]
  simp

end SurfaceConcordance.FreeFactorAction
