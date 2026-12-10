import VIIIFinal
import VIIISeifertUnimodular

/-! The original sphere and arbitrary-ambient conclusions. The determinant
of the skew form is derived from the signed geometric bank presentation. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.PhaseVIII.Reduced
open KnotChoice KnotChoice.Kleinian KnotChoice.SeifertGeometry
variable (mapping : ∀ g hg,MappingTheorems g hg)
    (cuts : ∀ g (hg : 3≤g),SurfaceBanks.Unparametrized (parameter g hg))
    (reverse : SurfaceBanks.ModelReversal) (strips : SurfaceSlit.Relative.OrientedRibbons)
    (slits : SurfaceSlit.UnmarkedSlits) (slitExtend : SurfaceSlit.SlitExtension)
    (orient : FundamentalClassTheorem) (disks : PalaisArc.Disks)
    (pages : Surfaces) (bank : BankPresentation)
    (realize : Friedl) (large : Kalfagianni)
    (domain : InvarianceOfDomain) (thin : TruncatedCusp)
    (rigid : DiscreteRigidity) (isoms : GeneralIsometryGroup) (free : FreeSubgroup)

include mapping cuts reverse strips slits slitExtend orient disks pages bank realize large domain thin rigid isoms free in
theorem both : Theorem_1_1 ∧ Corollary_1_2 :=
  Final.both mapping cuts reverse strips slits slitExtend orient disks pages bank
    (skew_of_disks disks bank) realize large domain thin rigid isoms free

include mapping cuts reverse strips slits slitExtend orient disks pages bank realize large domain thin rigid isoms free in
theorem theorem_1_1 : Theorem_1_1 :=
  (both mapping cuts reverse strips slits slitExtend orient disks pages bank realize large domain thin rigid isoms free).1

include mapping cuts reverse strips slits slitExtend orient disks pages bank realize large domain thin rigid isoms free in
theorem corollary_1_2 : Corollary_1_2 :=
  (both mapping cuts reverse strips slits slitExtend orient disks pages bank realize large domain thin rigid isoms free).2

end EmbeddedSurfaces.Geometry.PhaseVIII.Reduced
#print axioms EmbeddedSurfaces.Geometry.PhaseVIII.Reduced.theorem_1_1
#print axioms EmbeddedSurfaces.Geometry.PhaseVIII.Reduced.corollary_1_2
