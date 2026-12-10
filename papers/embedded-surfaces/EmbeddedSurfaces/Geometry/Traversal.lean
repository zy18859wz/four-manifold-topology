import EmbeddedSurfaces.Geometry.CoverCharacter

/-! Conversion from composition order to traversal order in the action of a positive deck generator. -/

noncomputable section

namespace EmbeddedSurfaces.Geometry.MeridianCover

variable {k : ℕ} {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
  {f : Y → X} {oY : Orientation k Y} {oX : Orientation (k+2) X}
  (P : MeridianCover f oY oX)

/-- The group of based loops multiplied in traversal order, as in v2. -/
abbrev TraversalGroup := (FundamentalGroup (OpenComplement f) P.basepoint)ᵐᵒᵖ

/-- The same geometric meridian and character on the traversal-order group. -/
def traversalMarking : Alexander.Marking P.TraversalGroup where
  character := MulOpposite.opMulEquiv.symm.toMonoidHom.comp P.character.op
  meridian := MulOpposite.op P.marking.meridian
  positive := P.character_meridian

/-- Inversion followed by passage to the opposite identifies the two kernels as groups. -/
def traversalKernelEquiv : P.character.ker ≃* P.traversalMarking.character.ker where
  toFun x := ⟨MulOpposite.op (x.val⁻¹), by
    change P.character (x.val⁻¹) = 1
    rw [map_inv, show P.character x.val = 1 from x.property, inv_one]⟩
  invFun y := ⟨y.val.unop⁻¹, by
    change P.character y.val.unop⁻¹ = 1
    rw [map_inv, show P.character y.val.unop = 1 from y.2, inv_one]⟩
  left_inv x := Subtype.ext (inv_inv x.val)
  right_inv y := Subtype.ext (congrArg MulOpposite.op (inv_inv y.val.unop))
  map_mul' x y := Subtype.ext (congrArg MulOpposite.op (mul_inv_rev x.val y.val))

/-- The lift of the positive meridian with both endpoints recorded. -/
def liftToGenerator : Path (P.lift 0) (P.generator.val (P.lift 0)) where
  toFun := P.lift
  continuous_toFun := P.lift.continuous
  source' := rfl
  target' := P.endpoint

/-- Apply the positive deck transformation to a loop and transport it back to
the chosen lift of the basepoint. -/
def basedDeck : FundamentalGroup P.total (P.lift 0) →* FundamentalGroup P.total (P.lift 0) :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath P.liftToGenerator.symm).toMonoidHom.comp
    (FundamentalGroup.map (P.generator.val : C(P.total, P.total)) (P.lift 0))

/-- In Mathlib's composition order, projection of the positive deck action
gives inverse meridian conjugation. -/
theorem project_basedDeck (g : FundamentalGroup P.total (P.lift 0)) :
    (P.fundamentalGroupEquivKernel (P.basedDeck g)).val =
      P.marking.meridian⁻¹ * (P.fundamentalGroupEquivKernel g).val * P.marking.meridian := by
  obtain ⟨g⟩ := g
  induction g using Path.Homotopic.Quotient.ind with
  | mk q =>
    apply CategoryTheory.End.ext
    let p : C(P.total, OpenComplement f) := ⟨P.projection, P.covering.continuous⟩
    let T : C(P.total, P.total) := P.generator.val
    let l := P.liftToGenerator
    change (Path.Homotopic.Quotient.mk
      ((l.symm.symm.trans ((q.map T.continuous).trans l.symm)).map p.continuous)) =
      Path.Homotopic.Quotient.mk (P.meridianPath.trans ((q.map p.continuous).trans P.meridianPath.symm))
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    funext t
    simp only [Path.symm_symm, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs <;> first | rfl | exact congrFun P.generator.property _

/-- In traversal order the conjugating element is exactly the positive meridian. -/
theorem traversal_basedDeck (g : FundamentalGroup P.total (P.lift 0)) :
    P.traversalKernelEquiv (P.fundamentalGroupEquivKernel (P.basedDeck g)) =
      MulAut.conjNormal P.traversalMarking.meridian
        (P.traversalKernelEquiv (P.fundamentalGroupEquivKernel g)) := by
  apply Subtype.ext
  apply MulOpposite.unop_injective
  change (P.fundamentalGroupEquivKernel (P.basedDeck g)).val⁻¹ =
    P.marking.meridian⁻¹ * ((P.fundamentalGroupEquivKernel g).val⁻¹ * P.marking.meridian)
  rw [project_basedDeck]
  group

end EmbeddedSurfaces.Geometry.MeridianCover
