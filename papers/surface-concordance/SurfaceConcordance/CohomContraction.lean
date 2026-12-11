import SurfaceConcordance.CohomBar
import SurfaceConcordance.FreeFactorInduced

/-! Chain contraction in degree one. The outer double-coset index is
untouched, so the same proof works for an infinite direct sum. -/
noncomputable section
namespace SurfaceConcordance.Bar
open Finsupp FreeFactorAction
variable {G Γ : Type*} [Group G] [Group Γ] (H K : Subgroup Γ)
    (B : Type*) [AddCommGroup B] (e : G ≃* H)

abbrev copiesRep : Representation ℤ G (Copies H K B) :=
  (regularCopies H K ℤ B).comp e.toMonoidHom

def cone0 : Copies H K B →ₗ[ℤ] (G →₀ Copies H K B) :=
  lsum ℤ fun d => lsum ℤ fun x =>
    (lsingle (e.symm x)⁻¹) ∘ₗ (lsingle d) ∘ₗ (lsingle (1:H))

def cone1 : (G →₀ Copies H K B) →ₗ[ℤ] (G × G →₀ Copies H K B) :=
  lsum ℤ fun g => lsum ℤ fun d => lsum ℤ fun x =>
    (lsingle ((e.symm x)⁻¹,g)) ∘ₗ (lsingle d) ∘ₗ (lsingle (1:H))

theorem cone0_single (d : Reps H K) (x : H) (b : B) :
    cone0 H K B e (single d (single x b)) =
      single (e.symm x)⁻¹ (single d (single 1 b)) := by
  simp only [cone0,lsum_single,LinearMap.comp_apply,lsingle_apply]

theorem cone1_single (g : G) (d : Reps H K) (x : H) (b : B) :
    cone1 H K B e (single g (single d (single x b))) =
      single ((e.symm x)⁻¹,g) (single d (single 1 b)) := by
  simp only [cone1,lsum_single,LinearMap.comp_apply,lsingle_apply]

theorem copies_single (g : G) (d : Reps H K) (x : H) (b : B) :
    copiesRep H K B e g (single d (single x b)) =
      single d (single (e g * x) b) :=
  regularCopies_single H K (R:=ℤ) d (e g) x b

theorem contract :
    d2 (copiesRep H K B e) ∘ₗ cone1 H K B e + cone0 H K B e ∘ₗ d1 (copiesRep H K B e) =
      LinearMap.id := by
  apply lhom_ext'
  intro g
  apply on_copies_ext H K
  intro d x b
  simp only [LinearMap.comp_apply,lsingle_apply,LinearMap.add_apply,LinearMap.id_apply,
    cone1_single,d2_single,d1_single,map_sub,copies_single,cone0_single,
    inv_inv,MulEquiv.apply_symm_apply,mul_one,map_mul,map_inv,MulEquiv.symm_apply_apply,
    mul_inv_rev]
  abel

theorem regular_homology : Subsingleton (H1 (copiesRep H K B e)) := by
  apply homology_vanish
  intro z hz
  refine ⟨cone1 H K B e z,?_⟩
  have h := LinearMap.congr_fun (contract H K B e) z
  simpa only [LinearMap.add_apply,LinearMap.comp_apply,hz,map_zero,add_zero,
    LinearMap.id_apply] using h

end SurfaceConcordance.Bar
