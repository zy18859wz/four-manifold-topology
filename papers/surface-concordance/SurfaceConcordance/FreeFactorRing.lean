import SurfaceConcordance.FreeFactorTensor

/-! Upgrade the equivariance calculation to linearity over the entire group
algebra by finite sums of monomials. -/
noncomputable section
namespace SurfaceConcordance.FreeFactorAction
open scoped MonoidAlgebra
open Representation

variable {R G B V : Type*} [CommRing R] [Group G] [AddCommGroup B] [Module R B]
    [AddCommGroup V] [Module R V]

def overGroupRing (ρ : Representation R G B) (σ : Representation R G V)
    (e : B ≃ₗ[R] V) (comm : ∀ g b, e (ρ g b) = σ g (e b)) :
    ρ.asModule ≃ₗ[R[G]] σ.asModule where
  toFun b := σ.asModuleEquiv.symm (e (ρ.asModuleEquiv b))
  invFun v := ρ.asModuleEquiv.symm (e.symm (σ.asModuleEquiv v))
  left_inv := by intro b; simp
  right_inv := by intro v; simp
  map_add' := by intro b c; simp
  map_smul' r b := by
    apply σ.asModuleEquiv.injective
    simp only [LinearEquiv.apply_symm_apply,Representation.asModuleEquiv_map_smul,RingHom.id_apply]
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
    | single g t => simp [comm]

theorem overGroupRing_apply (ρ : Representation R G B) (σ : Representation R G V)
    (e : B ≃ₗ[R] V) (comm : ∀ g b, e (ρ g b) = σ g (e b)) (b : B) :
    σ.asModuleEquiv (overGroupRing ρ σ e comm (ρ.asModuleEquiv.symm b)) = e b := by
  change σ.asModuleEquiv (σ.asModuleEquiv.symm (e (ρ.asModuleEquiv (ρ.asModuleEquiv.symm b)))) = e b
  simp

end SurfaceConcordance.FreeFactorAction
