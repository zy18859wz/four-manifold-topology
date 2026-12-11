import SurfaceConcordance.QiaoSum
import SurfaceConcordance.SevenRotateSplit

/-! The full signed index set. No restriction on winding is used. -/
noncomputable section
namespace SurfaceConcordance.Qiao.Full
open Geometric Raised
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {G K : Type*} [Group G] [Group K] (H : Subgroup G) (J : Subgroup K)
    (σ : K ≃* G × Multiplicative ℤ)
    (image : ∀ a, a ∈ J ↔ (σ a).1 ∈ H ∧ (σ a).2 = 1)
include image

def split : Label J → SignedTarget.Index H :=
  Quotient.lift (fun a => (label H (σ a).1, (σ a).2.toAdd)) (by
    intro a b e
    obtain ⟨u,hu,v,hv,rfl⟩ := DoubleCoset.rel_iff.mp e
    obtain ⟨h₁,h₂⟩ := (image u).mp hu
    obtain ⟨h₃,h₄⟩ := (image v).mp hv
    apply Prod.ext
    · exact DoubleCoset.eq.mpr ⟨_,h₁,_,h₃,by simp⟩
    · simp [h₂,h₄])

theorem split_label (a : K) :
    split H J σ image (label J a) = (label H (σ a).1, (σ a).2.toAdd) := rfl

@[simp] theorem split_unit : split H J σ image (label J 1) = SignedTarget.unitIndex H := by
  rw [split_label,map_one]; rfl

theorem split_reverse (d : Label J) :
    split H J σ image (reverseLabel J d) = SignedTarget.reverse H (split H J σ image d) := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep d
  change split H J σ image (label J a⁻¹) = SignedTarget.reverse H (split H J σ image (label J a))
  rw [split_label,split_label,map_inv]; rfl

theorem split_bij : Function.Bijective (split H J σ image) := by
  constructor
  · intro d d' e
    obtain ⟨a,rfl⟩ := Quotient.exists_rep d
    obtain ⟨b,rfl⟩ := Quotient.exists_rep d'
    change (label H (σ a).1, (σ a).2.toAdd) = (label H (σ b).1, (σ b).2.toAdd) at e
    obtain ⟨u,hu,v,hv,eq⟩ := DoubleCoset.eq.mp (congrArg Prod.fst e)
    have en : (σ a).2 = (σ b).2 := congrArg (fun x : Label H × ℤ => Multiplicative.ofAdd x.2) e
    have hm (x : G) (hx : x ∈ H) : σ.symm (x,1) ∈ J :=
      (image _).mpr (by simpa using hx)
    refine DoubleCoset.eq.mpr ⟨_,hm u hu,_,hm v hv,σ.injective ?_⟩
    rw [map_mul,map_mul,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
    exact Prod.ext eq (by simp [en])
  · rintro ⟨d,n⟩
    obtain ⟨a,rfl⟩ := Quotient.exists_rep d
    refine ⟨label J (σ.symm (a,Multiplicative.ofAdd n)),?_⟩
    rw [split_label,MulEquiv.apply_symm_apply]; rfl

def indices : Label J ≃ SignedTarget.Index H :=
  Equiv.ofBijective _ (split_bij H J σ image)

theorem indices_unit :
    (indices H J σ image).symm (SignedTarget.unitIndex H) = label J 1 :=
  (indices H J σ image).symm_apply_eq.mpr (split_unit H J σ image).symm

theorem indices_reverse (i : SignedTarget.Index H) :
    (indices H J σ image).symm (SignedTarget.reverse H i) =
      reverseLabel J ((indices H J σ image).symm i) := by
  apply (indices H J σ image).injective
  rw [Equiv.apply_symm_apply]
  exact (split_reverse H J σ image _).trans
    (congrArg (SignedTarget.reverse H) ((indices H J σ image).apply_symm_apply i)) |>.symm

end SurfaceConcordance.Qiao.Full
