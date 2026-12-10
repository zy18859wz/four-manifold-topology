import IXHyperSpin
import IXHyperJacobianSign

/-! The explicit projective action has positive determinant everywhere, by transvection
generation and constancy of the Jacobian sign on the connected upper half-space. -/
noncomputable section
open Function Set Topology Matrix
open scoped MatrixGroups
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius

theorem sl_positive (a : SL) : IsPositive (slAction a) := by
  refine Matrix.SL2.transvection_induction (fun a=>IsPositive (slAction a)) ?_ ?_ a
  · intro i j h c
    have dbl : c=c/2+c/2 := by ring
    rw [dbl,Matrix.SpecialLinearGroup.transvection_add,map_mul]
    exact HyperJacobian.positive_square _ (sl_distance _)
  · intro b c hb hc
    rw [map_mul]
    exact HyperJacobian.positive_mul _ _ (sl_distance b) (sl_distance c) hb hc

theorem psl_positive (a : PSL) : IsPositive (pslAction a) := by
  obtain ⟨a,rfl⟩:=QuotientGroup.mk'_surjective (Subgroup.center SL) a
  exact sl_positive a

/-- Only the converse isometry classification for the canonical matrix action.
All point maps, group laws, projectivization, faithfulness, smooth orientation
and preservation of the hyperbolic distance in the forward direction are proved. -/
def Classification : Prop := ∀ u : Upper ≃ₜ Upper,
  (∀ p q,coshDistance (u p) (u q)=coshDistance p q) → IsPositive u → ∃ a : SL,slAction a=u

def canonical (c : Classification) : MatrixAction where
  act:=pslAction
  faithful:=psl_faithful
  xy:=apply_xy
  height:=apply_height
  onto:=by
    ext u
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨psl_distance a,psl_positive a⟩
    · rintro ⟨metric,positive⟩
      obtain ⟨a,rfl⟩:=c u metric positive
      exact ⟨proj a,rfl⟩

end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius.psl_positive
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius.canonical
