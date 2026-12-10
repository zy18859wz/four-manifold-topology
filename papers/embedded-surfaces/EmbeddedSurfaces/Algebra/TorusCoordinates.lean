import EmbeddedSurfaces.Algebra.ConjugatedDouble
noncomputable section
namespace EmbeddedSurfaces.TorusCoordinates
open Function
local notation "Z" => Multiplicative ℤ
variable {H : Type*} [Group H] (e : Z × Z →* H)
def meridian := e ((.ofAdd 1 : Z),1)
def slope := e (1,(.ofAdd 1 : Z))

theorem coordinates (z : Z × Z) : e z=(meridian e)^z.1.toAdd*(slope e)^z.2.toAdd := by
  have eqn : z = ((z.1,1) : Z × Z)*(1,z.2) := by simp
  calc
    e z=e (z.1,1)*e (1,z.2) := (congrArg e eqn).trans (e.map_mul _ _)
    _ = _ := congrArg₂ _ (MonoidHom.apply_mint H (e.comp (MonoidHom.inl Z Z)) z.1)
      (MonoidHom.apply_mint H (e.comp (MonoidHom.inr Z Z)) z.2)

theorem detect (χ : H →* Z) (hm : χ (meridian e)=.ofAdd 1) (hs : χ (slope e)=1)
    (z : Z × Z) : χ (e z)=z.1 := by
  rw [coordinates,map_mul,map_zpow,map_zpow,hm,hs,one_zpow,mul_one]
  exact (MonoidHom.apply_mint _ (MonoidHom.id Z) z.1).symm

theorem injective (χ : H →* Z) (hm : χ (meridian e)=.ofAdd 1) (hs : χ (slope e)=1)
    (inf : ¬IsOfFinOrder (slope e)) : Injective e := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨a,b⟩ he
  have ha : a=1 := (detect e χ hm hs (a,b)).symm.trans ((congrArg χ he).trans χ.map_one)
  subst a
  rw [coordinates] at he
  change (meridian e) ^ (0:ℤ) * (slope e) ^ b.toAdd=1 at he
  rw [zpow_zero,one_mul] at he
  have hb := injective_zpow_iff_not_isOfFinOrder.mpr inf (he.trans (zpow_zero _).symm)
  exact Prod.ext rfl (congrArg Multiplicative.ofAdd hb)

end EmbeddedSurfaces.TorusCoordinates
#print axioms EmbeddedSurfaces.TorusCoordinates.injective
