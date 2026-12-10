import OrientedKnotSupply
import PhysicalHistoryLaurent

/-! Vanishing of the integral Alexander module depends only on the
commutator subgroup of a knot group with cyclic abelianization. -/
noncomputable section
open Function
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice
open Alexander Rim Rim.History Rim.Cutoff
variable {S : ClosedOriented 2} {o₁ : Orientation 1 (StandardSphere 1)}
  {o₃ : Orientation 3 (StandardSphere 3)}

/-- A site using this long knot has zero Alexander module for every cutoff
and every allowed marking. No based comparison of the two meridians is
needed for the vanishing conclusion. -/
theorem FramedInput.trivial_site (J : FramedInput o₁ o₃)
    (h : Subsingleton J.closedKnot.cover.AlexanderModule) (A : Site S)
    (k : A.knot=J.model.frame.arc) :
    Subsingleton (Carrier (PhysicalLaurent.siteMark A)) := by
  let P := J.closedKnot.cover
  let a := P.traversalMarking
  let b := PhysicalLaurent.siteMark A
  let j : OpenComplement A.knot.arc ≃ₜ OpenComplement J.closedKnot.knot.val := by
    rw [k]
    exact J.model.exterior
  let e := sliceBaseChange A.cutoff P j
  have ha : a.character.ker=commutator P.TraversalGroup :=
    P.coordinateCharacter_ker (MulEquiv.refl _)
  have hb := PositiveAbelianization.ker_character
    (PositiveAbelianization.of_equiv b A.marking A.positive)
  have hk : a.character.ker.map e.toMonoidHom=b.character.ker := by
    rw [ha,hb,map_commutator_of_surjective e.surjective]
  let f := (e.subgroupMap a.character.ker).trans (MulEquiv.subgroupCongr hk)
  let transfer : Carrier a ≃+ Carrier b := f.abelianizationCongr.toAdditive
  letI : Subsingleton P.AlexanderModule := h
  letI : Subsingleton (Carrier a) := P.alexanderComparison.symm.injective.subsingleton
  exact transfer.symm.injective.subsingleton
end EmbeddedSurfaces.Geometry.KnotChoice
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.FramedInput.trivial_site
