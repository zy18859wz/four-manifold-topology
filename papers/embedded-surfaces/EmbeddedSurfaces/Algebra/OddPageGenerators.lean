import EmbeddedSurfaces.Algebra.OddDoublePresentation
import Mathlib.GroupTheory.FreeGroup.Basic

/-! A primitive peripheral element uses up one abelian generator in the
two-page presentation. We give an epimorphism onto surface group × ℤ
using exactly the original 2g page generators and the bridging letter. -/
noncomputable section
open Function
namespace EmbeddedSurfaces.OddDouble
variable {ι U : Type} [Group U] (C W : Subgroup U)
local notation "G" => Surface C W
local notation "u" => upper C W
local notation "v" => lower C W
local notation "t" => stableLoop C W
local notation "Z" => Multiplicative ℤ
private theorem contains_pages (S : Subgroup G)
    (hu : ∀ x, u x ∈ S) (hv : ∀ x, v x ∈ S) (ht : t ∈ S) : ∀ x, x ∈ S := by
  let P := fromPages C W ((u).codRestrict S hu) ((v).codRestrict S hv) ⟨t,ht⟩
    (fun x => Subtype.ext (preferred_relation C W x)) (fun x => Subtype.ext (other_relation C W x))
  have h : S.subtype.comp P = MonoidHom.id _ := pages_ext C W
    (fun x => by change ((P (u x)).val : G)=_; simp only [P,fromPages_upper]; rfl)
    (fun x => by change ((P (v x)).val : G)=_; simp only [P,fromPages_lower]; rfl)
    (by change ((P t).val : G)=_; simp only [P,fromPages_letter]; rfl)
  intro x
  have hx : (P x).val=x := DFunLike.congr_fun h x
  exact hx ▸ (P x).property

/-- A signed peripheral character takes one element of the nonpreferred
edge group to 1. No peripheral basis or relator word is needed. -/
theorem generates_with_integer (b : FreeGroup ι ≃* U) (χ : U →* Z) (d : W)
    (unit : χ d=Multiplicative.ofAdd 1) :
    ∃ f : FreeGroup ((ι ⊕ ι) ⊕ Unit) →* G × Z, Surjective f := by
  let L := ((u).prod χ).comp b.toMonoidHom
  let R := ((v).prod (1 : U →* Z)).comp b.toMonoidHom
  let f := FreeGroup.lift (Sum.elim (Sum.elim (fun i => L (FreeGroup.of i))
    (fun i => R (FreeGroup.of i))) (fun _ : Unit => (t,(1:Z))))
  have hL : f.comp (FreeGroup.map (fun i : ι => Sum.inl (Sum.inl i))) = L := FreeGroup.ext_hom _ _ fun i => by simp [f]
  have hR : f.comp (FreeGroup.map (fun i : ι => Sum.inl (Sum.inr i))) = R := FreeGroup.ext_hom _ _ fun i => by simp [f]
  have hmL (x : U) : (u x,χ x) ∈ f.range :=
    ⟨_,(DFunLike.congr_fun hL (b.symm x)).trans (congrArg ((u).prod χ) (b.apply_symm_apply _))⟩
  have hmR (x : U) : (v x,(1:Z)) ∈ f.range :=
    ⟨_,(DFunLike.congr_fun hR (b.symm x)).trans (congrArg ((v).prod (1 : U →* Z)) (b.apply_symm_apply _))⟩
  have ht : (t,(1:Z)) ∈ f.range := ⟨FreeGroup.of (.inr ()),FreeGroup.lift_apply_of⟩
  have hcon : (u d,(1:Z)) ∈ f.range := by
    have h := f.range.mul_mem (f.range.mul_mem ht (hmR d)) (f.range.inv_mem ht)
    simpa only [other_relation C W d, MulAut.conj_apply,Prod.mk_mul_mk,Prod.inv_mk,inv_one,mul_one] using h
  have h_one : ((1:G),Multiplicative.ofAdd (1:ℤ)) ∈ f.range := by
    have h := f.range.mul_mem (f.range.inv_mem hcon) (hmL d)
    simpa only [Prod.mk_mul_mk,Prod.inv_mk,inv_mul_cancel,inv_one,one_mul,unit] using h
  have central (z : Z) : ((1:G),z) ∈ f.range := by
    have h := f.range.zpow_mem h_one z.toAdd
    have hz : (Multiplicative.ofAdd (1:ℤ))^z.toAdd=z := by
      apply Multiplicative.toAdd.injective
      change z.toAdd • (1:ℤ)=z.toAdd
      simp
    simpa [hz] using h
  let inc := MonoidHom.inl G Z
  let S : Subgroup G := f.range.comap inc
  have upper_mem (x : U) : u x ∈ S := by
    change (u x,(1:Z)) ∈ f.range
    simpa using f.range.mul_mem (hmL x) (central (χ x)⁻¹)
  have all := contains_pages C W S upper_mem hmR ht
  refine ⟨f,fun x => ?_⟩
  obtain ⟨x,z⟩ := x
  have h : (x,(1:Z)) ∈ f.range := all x
  exact (show (x,z) ∈ f.range by simpa using f.range.mul_mem h (central z))

end EmbeddedSurfaces.OddDouble
