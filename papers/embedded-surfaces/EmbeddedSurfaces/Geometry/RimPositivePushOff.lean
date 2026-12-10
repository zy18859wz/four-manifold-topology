import EmbeddedSurfaces.Geometry.RimSuccessorCharacter

/-! The genuine abelianization and uniqueness of the signed meridional
character for a push-off with derived-valued image. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Rim.SuccessorCharacter
open Alexander PositiveAbelianization Group.Abelianization

theorem Normalized.signed_abelianization {G S : Type*} [Group G] [Group S]
    {m : G} {push : S →* G} {localCyclicity : Prop}
    (h : Normalized m push localCyclicity) (hc : localCyclicity) :
    ∃ e : Group.Abelianization G ≃* Multiplicative ℤ,
      e (of m) = .ofAdd 1 ∧ (∀ x, of (push x)=1) ∧ push.range ≤ commutator G ∧
      ∀ η : G →* Multiplicative ℤ, η m=.ofAdd 1 → η=e.toMonoidHom.comp of := by
  obtain ⟨η,pos,null,hk⟩ := h
  obtain ⟨ker,sub⟩ := hk hc
  let a : Marking G := ⟨η,m,pos⟩
  have generated : Generated a := by
    intro x
    have z : powers a (η x) * x⁻¹ ∈ η.ker := by
      change η (_*_) = 1
      rw [map_mul,map_inv,show η (powers a (η x))=η x from character_powers a _,mul_inv_cancel]
    rw [ker,←ker_of] at z
    exact mul_inv_eq_one.mp (by
      simpa only [map_mul,map_inv] using (show of (powers a (η x) * x⁻¹)=1 from z))
  refine ⟨equiv generated,pos,?_,sub,fun τ ht => unique_character generated τ ht⟩
  intro x
  apply (equiv generated).injective
  exact (DFunLike.congr_fun null x).trans (map_one _).symm

end EmbeddedSurfaces.Geometry.Rim.SuccessorCharacter
#print axioms EmbeddedSurfaces.Geometry.Rim.SuccessorCharacter.Normalized.signed_abelianization
