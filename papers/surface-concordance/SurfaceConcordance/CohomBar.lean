import SurfaceConcordance.CohomBasic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-! The low-dimensional bar complex with arbitrary abelian coefficients.
The signs and inverse convention agree with Mathlib's GroupHomology.LowDegree.
Here the group and coefficient module can live in unrelated universes. -/
noncomputable section
namespace SurfaceConcordance.Bar
open Finsupp
variable {G M : Type*} [Group G] [AddCommGroup M]
    (ρ : Representation ℤ G M)

def d1 : (G →₀ M) →ₗ[ℤ] M := lsum ℤ fun g => ρ g⁻¹ - LinearMap.id

def d2 : (G × G →₀ M) →ₗ[ℤ] (G →₀ M) :=
  lsum ℤ fun g => lsingle g.2 ∘ₗ ρ g.1⁻¹ - lsingle (g.1 * g.2) + lsingle g.1

@[simp] theorem d1_single (g : G) (m : M) :
    d1 ρ (single g m) = ρ g⁻¹ m - m := by simp [d1]

@[simp] theorem d2_single (g h : G) (m : M) :
    d2 ρ (single (g,h) m) = single h (ρ g⁻¹ m) - single (g*h) m + single g m := by
  simp [d2]

theorem d1_d2 : (d1 ρ) ∘ₗ (d2 ρ) = 0 := by
  apply lhom_ext
  rintro ⟨g,h⟩ m
  simp only [LinearMap.comp_apply,d2_single,map_add,map_sub,d1_single,mul_inv_rev,
    map_mul,Module.End.mul_apply,LinearMap.zero_apply]
  abel

def delta0 : M →ₗ[ℤ] (G → M) where
  toFun m g := ρ g m - m
  map_add' x y := by ext g; simp only [Pi.add_apply,map_add,add_sub_add_comm]
  map_smul' a m := by ext g; simp only [Pi.smul_apply,map_smul,smul_sub,RingHom.id_apply]

def delta1 : (G → M) →ₗ[ℤ] (G × G → M) where
  toFun c g := ρ g.1 (c g.2) - c (g.1 * g.2) + c g.1
  map_add' c d := by
    ext g
    simp only [Pi.add_apply,map_add]
    abel
  map_smul' a c := by
    ext g
    simp only [Pi.smul_apply,map_smul,smul_sub,smul_add,RingHom.id_apply]

theorem mem_cocycle (c : G → M) :
    c ∈ (delta1 ρ).ker ↔ ∀ g h, c (g*h) = c g + ρ g (c h) := by
  rw [LinearMap.mem_ker,funext_iff]
  constructor
  · intro hc g h
    have he : ρ g (c h) - c (g*h) + c g = 0 := hc (g,h)
    exact (sub_eq_zero.mp (show c g + ρ g (c h) - c (g*h) = 0 by
      rw [← he]; abel)).symm
  · rintro hc ⟨g,h⟩
    change ρ g (c h) - c (g*h) + c g = 0
    rw [hc]
    abel

theorem delta1_delta0 : (delta1 ρ) ∘ₗ (delta0 ρ) = 0 := by
  apply LinearMap.ext
  intro m
  change delta1 ρ (delta0 ρ m) = 0
  rw [← LinearMap.mem_ker,mem_cocycle]
  intro g h
  change ρ (g*h) m - m = ρ g m - m + ρ g (ρ h m - m)
  rw [map_mul,Module.End.mul_apply,map_sub]
  abel

abbrev H1 := (d1 ρ).ker ⧸ (d2 ρ).range.comap (d1 ρ).ker.subtype
abbrev Hup1 := (delta1 ρ).ker ⧸ (delta0 ρ).range.comap (delta1 ρ).ker.subtype

theorem vanish_iff : H1Vanishing ρ ↔ Subsingleton (Hup1 ρ) := by
  constructor
  · intro exactness
    suffices h : ∀ x : Hup1 ρ, x = 0 from ⟨fun a b => (h a).trans (h b).symm⟩
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ c =>
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      obtain ⟨m,hm⟩ := exactness c.val ((mem_cocycle ρ c.val).mp c.property)
      exact ⟨m,funext fun g => (hm g).symm⟩
  · intro _ c hc
    let z : (delta1 ρ).ker := ⟨c,(mem_cocycle ρ c).mpr hc⟩
    have h : (Submodule.Quotient.mk z : Hup1 ρ) = 0 := Subsingleton.elim _ _
    obtain ⟨m,hm⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    exact ⟨m,fun g => (congrFun hm g).symm⟩

theorem homology_vanish (h : ∀ z, d1 ρ z = 0 → ∃ w, d2 ρ w = z) : Subsingleton (H1 ρ) := by
  suffices hz : ∀ z : H1 ρ, z = 0 from ⟨fun a b => (hz a).trans (hz b).symm⟩
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ u =>
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact h u.val (LinearMap.mem_ker.mp u.property)

end SurfaceConcordance.Bar
