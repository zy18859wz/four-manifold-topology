import VIIIAlexanderCoinvariants
import VIIISeifertSpecialization
import VIIIAlternatingDeterminant
import VIIIAssembly
import VIIIPalaisLong

/-! The signed knot cover and the bank presentation imply the required
determinant identity for every geometric Seifert basis. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.PhaseVIII
open KnotChoice KnotChoice.SeifertGeometry KnotChoice.Kleinian

/-- A geometric bank presentation of a positive knot cover has determinant
one after antisymmetrizing its Seifert matrix. -/
theorem skew_of_bank (gen : ClassicalSupply.PositiveGenerator (round 0) (round 2))
    (bank : BankPresentation) : SkewUnimodular := by
  intro K
  obtain ⟨J,rfl⟩ := covered_of_meridian _ _ (ClassicalSupply.meridional gen) K
  intro P n b l links
  obtain ⟨e⟩ := bank J P n b l links
  let V := entries b l
  have unit := skew_unit_of_surjective V
    (Alexander.variable_sub_one_transfer e J.cover.variable_sub_one_surjective)
  have positive := skew_det_nonnegative V
  change (V-V.transpose).det=1
  rcases Int.isUnit_eq_one_or unit with h | h
  · exact h
  · omega

theorem skew_of_disks (disks : PalaisArc.Disks) (bank : BankPresentation) : SkewUnimodular :=
  skew_of_bank (KnotClosure.primitive (PalaisArc.parametrized (PalaisArc.germs_of_disks disks))
    (round 0) (round 2)) bank

end EmbeddedSurfaces.Geometry.PhaseVIII
#print axioms EmbeddedSurfaces.Geometry.PhaseVIII.skew_of_bank
#print axioms EmbeddedSurfaces.Geometry.PhaseVIII.skew_of_disks
