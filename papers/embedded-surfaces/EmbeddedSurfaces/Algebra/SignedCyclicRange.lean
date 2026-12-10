import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! Integral coordinates on the image of an oriented infinite cyclic group. -/
noncomputable section
namespace EmbeddedSurfaces.SignedCyclicRange
open Function
local notation "Z" => Multiplicative ℤ
variable {A B : Type*} [Group A] [Group B] (f : A →* B) (base : Z ≃* A) (w : B)
variable (hw : f (base (.ofAdd 1))=w) (hi : ¬IsOfFinOrder w)

def signedRange : Z ≃* f.range := by
  let e := f.rangeRestrict.comp base.toMonoidHom
  apply MulEquiv.ofBijective e
  refine ⟨?_,f.rangeRestrict_surjective.comp base.surjective⟩
  intro x y eq
  have signed (z : Z) : (f (base z))=w^z.toAdd :=
    (MonoidHom.apply_mint B (f.comp base.toMonoidHom) z).trans (congrArg (fun l : B => l^z.toAdd) hw)
  apply Multiplicative.toAdd.injective
  apply injective_zpow_iff_not_isOfFinOrder.mpr hi
  exact (signed x).symm.trans ((congrArg Subtype.val eq).trans (signed y))

theorem generator : (signedRange f base w hw hi (.ofAdd 1)).val=w := hw
end EmbeddedSurfaces.SignedCyclicRange
#print axioms EmbeddedSurfaces.SignedCyclicRange.signedRange
#print axioms EmbeddedSurfaces.SignedCyclicRange.generator
