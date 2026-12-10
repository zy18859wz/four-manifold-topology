import VIIIPrincipal
import VIIIProjectiveIsometries
import VIIIInfiniteVolumeHomology
import VIIITruncatedCusp

/-! The exact geometric assertions from classical geometric subgroup laws,
the upper-half-space isometry group, and embedded truncated cusps. -/
noncomputable section
open OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.PhaseVIII
open KnotChoice KnotChoice.SeifertGeometry KnotChoice.Kleinian

theorem classical_hyperbolic (mapping : ∀ g hg,MappingTheorems g hg)
    (cuts : ∀ g (hg : 3≤g),SurfaceBanks.Unparametrized (parameter g hg))
    (banksExtend : SurfaceBanks.BoundaryExtension) (strips : SurfaceSlit.LocalRectangles)
    (slits : SurfaceSlit.UnmarkedSlits) (slitExtend : SurfaceSlit.SlitExtension)
    (orient : FundamentalClassTheorem) (disks : PalaisArc.Disks)
    (pages : Surfaces) (bank : BankPresentation) (skew : SkewUnimodular)
    (realize : Friedl) (large : Kalfagianni)
    (domain : InvarianceOfDomain) (thin : TruncatedCusp)
    (mostow : Mostow) (fg : LatticeGeneration) (rank : InfiniteVolumeHomology)
    (isoms : GeneralIsometryGroup) (free : FreeSubgroup) : Theorem_1_1 ∧ Corollary_1_2 := by
  let param:=PalaisArc.parametrized (PalaisArc.germs_of_disks disks)
  apply construct mapping cuts banksExtend strips slits slitExtend orient
  intro o₁ o₃ r₁ r₃
  obtain rfl:=round_unique r₁
  obtain rfl:=round_unique r₃
  have gen:=KnotClosure.primitive param (round 0) (round 2)
  have forms:=exists_form gen pages
  have pres:=presentation_from_bases bank
  apply ClassicalSupply.supply (invariants forms)
    (matrix_inputs gen forms pres (seifertType_from_bases skew) realize large) gen pres
  · intro J h
    exact KnotClosure.oriented_model param J (peripheral (ends_of_truncation thin) (solid_openness domain) h)
  · exact geometric_group_facts isoms free
  · exact index_laws mostow fg (rank_of_infinite_volume rank) _ _

end EmbeddedSurfaces.Geometry.PhaseVIII
#print axioms EmbeddedSurfaces.Geometry.PhaseVIII.classical_hyperbolic
