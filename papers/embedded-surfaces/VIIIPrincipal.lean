import VIIIAssembly
import VIIIPalaisLong
import VIIIHyperbolicCusps

/-! The unchanged geometric statements, with explicit inputs to the
surface, differential topology, Seifert and hyperbolic arguments. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.PhaseVIII
open KnotChoice KnotChoice.SeifertGeometry KnotChoice.Kleinian
variable (mapping : ∀ g hg,MappingTheorems g hg)
    (cuts : ∀ g (hg : 3≤g),SurfaceBanks.Unparametrized (parameter g hg))
    (banksExtend : SurfaceBanks.BoundaryExtension) (strips : SurfaceSlit.LocalRectangles)
    (slits : SurfaceSlit.UnmarkedSlits) (slitExtend : SurfaceSlit.SlitExtension)
    (orient : FundamentalClassTheorem) (disks : PalaisArc.Disks)
    (pages : Surfaces) (bank : BankPresentation) (skew : SkewUnimodular)
    (realize : Friedl) (large : Kalfagianni)
    (domain : InvarianceOfDomain) (cusps : CuspEnds)
    (mostow : Mostow) (fg : LatticeGeneration) (rank : SubgroupRank)
    (linear : LinearHolonomy) (domains : SchottkyDomains)

include mapping cuts banksExtend strips slits slitExtend orient disks pages bank skew realize large domain cusps mostow fg rank linear domains in
theorem both : Theorem_1_1 ∧ Corollary_1_2 :=
  construct mapping cuts banksExtend strips slits slitExtend orient
    (knot_inputs (PalaisArc.parametrized (PalaisArc.germs_of_disks disks))
      pages bank skew realize large (fun _ h=>peripheral cusps (solid_openness domain) h)
      mostow fg rank linear domains)

include mapping cuts banksExtend strips slits slitExtend orient disks pages bank skew realize large domain cusps mostow fg rank linear domains in
theorem theorem_1_1 : Theorem_1_1 :=
  (both mapping cuts banksExtend strips slits slitExtend orient disks pages bank skew realize large domain cusps mostow fg rank linear domains).1

include mapping cuts banksExtend strips slits slitExtend orient disks pages bank skew realize large domain cusps mostow fg rank linear domains in
theorem corollary_1_2 : Corollary_1_2 :=
  (both mapping cuts banksExtend strips slits slitExtend orient disks pages bank skew realize large domain cusps mostow fg rank linear domains).2

end EmbeddedSurfaces.Geometry.PhaseVIII
#print axioms EmbeddedSurfaces.Geometry.PhaseVIII.theorem_1_1
#print axioms EmbeddedSurfaces.Geometry.PhaseVIII.corollary_1_2
