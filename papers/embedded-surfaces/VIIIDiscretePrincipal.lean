import VIIIDiscreteKnotSupply

/-! Direct finite-index separation through the discrete faithful representation
form of Mostow–Prasad rigidity, with no Betti bound or compact-core input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace EmbeddedSurfaces.Geometry.PhaseVIII
open KnotChoice KnotChoice.Kleinian KnotChoice.SeifertGeometry ConditionalSphere
open Rim Rim.History Seed Seed.FillTransport ProductChartTurn
open private arbitrary_ambient sphere from VIIIHyperbolicAssembly

theorem discrete_principal (mapping : ∀ g hg,MappingTheorems g hg)
    (cuts : ∀ g (hg : 3≤g),SurfaceBanks.Unparametrized (parameter g hg))
    (banksExtend : SurfaceBanks.BoundaryExtension) (strips : SurfaceSlit.LocalRectangles)
    (slits : SurfaceSlit.UnmarkedSlits) (slitExtend : SurfaceSlit.SlitExtension)
    (orient : FundamentalClassTheorem) (disks : PalaisArc.Disks)
    (pages : Surfaces) (bank : BankPresentation) (skew : SkewUnimodular)
    (realize : Friedl) (large : Kalfagianni)
    (domain : InvarianceOfDomain) (thin : TruncatedCusp)
    (rigid : DiscreteRigidity) (isoms : GeneralIsometryGroup) (free : FreeSubgroup) :
    Theorem_1_1 ∧ Corollary_1_2 := by
  let param:=PalaisArc.parametrized (PalaisArc.germs_of_disks disks)
  let gen:=KnotClosure.primitive param (round 0) (round 2)
  have sel:=DiscreteSupply.select rigid gen (exists_form gen pages) (presentation_from_bases bank)
    (seifertType_from_bases skew) realize large
    (fun J h=>KnotClosure.oriented_model param J (peripheral (ends_of_truncation thin) (solid_openness domain) h))
    (geometric_group_facts isoms free)
  let make (g : ℕ) (hg : 3≤g) (J : Covered (round 0) (round 2)) : PortableFamily hg J := by
    let all:=(mapping g hg).laws orient
    let both:=banks (mapping g hg) (cuts g hg) banksExtend
    have spans:=SurfaceSlit.transitivity strips (SurfaceSlit.slit_classification slits slitExtend)
    let tests : SurfaceInputs g hg:=⟨all,SpanningArc.relative both spans⟩
    exact DiscreteSupply.portable hg tests J (sel J)
  constructor
  · intro g hg K
    obtain ⟨J,eqK⟩:=covered_of_meridian (round 0) (round 2) (ClassicalSupply.meridional gen) K
    refine ⟨round 3,round_positive 3,?_⟩
    rw [←eqK]
    exact sphere hg ((mapping g hg).laws orient) J (round_positive 0) (round_positive 2) (round 3)
      (LocalOrientation.chartBasis _ _) (make g hg J)
  · intro X conn g hg K
    letI:=conn
    obtain ⟨J,eqK⟩:=covered_of_meridian (round 0) (round 2) (ClassicalSupply.meridional gen) K
    rw [←eqK]
    exact arbitrary_ambient hg ((mapping g hg).laws orient) J (round_positive 0) (round_positive 2) X
      (LocalOrientation.chartBasis _ _) (localization orient X) (make g hg J)

end EmbeddedSurfaces.Geometry.PhaseVIII
#print axioms EmbeddedSurfaces.Geometry.PhaseVIII.discrete_principal
