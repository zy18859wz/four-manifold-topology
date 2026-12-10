import VIIIDiscreteKnotSupply
import VIIINativeCollars
import VIIIRelativeSurface
import VIIICapOrientation

/-! Direct finite-index separation through the discrete faithful representation
form of Mostow–Prasad rigidity, with no Betti bound or compact-core input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace EmbeddedSurfaces.Geometry.PhaseVIII.Final
open KnotChoice KnotChoice.Kleinian KnotChoice.SeifertGeometry ConditionalSphere
open Rim Rim.History Seed Seed.FillTransport ProductChartTurn
open private arbitrary_ambient sphere from VIIIHyperbolicAssembly

variable (mapping : ∀ g hg,MappingTheorems g hg)
    (cuts : ∀ g (hg : 3≤g),SurfaceBanks.Unparametrized (parameter g hg))
    (reverse : SurfaceBanks.ModelReversal) (strips : SurfaceSlit.Relative.OrientedRibbons)
    (slits : SurfaceSlit.UnmarkedSlits) (slitExtend : SurfaceSlit.SlitExtension)
    (orient : FundamentalClassTheorem) (disks : PalaisArc.Disks)
    (pages : Surfaces) (bank : BankPresentation) (skew : SkewUnimodular)
    (realize : Friedl) (large : Kalfagianni)
    (domain : InvarianceOfDomain) (thin : TruncatedCusp)
    (rigid : DiscreteRigidity) (isoms : GeneralIsometryGroup) (free : FreeSubgroup)

include mapping cuts reverse strips slits slitExtend orient disks pages bank skew realize large domain thin rigid isoms free in
theorem both :
    Theorem_1_1 ∧ Corollary_1_2 := by
  let param:=PalaisArc.parametrized (PalaisArc.germs_of_disks disks)
  let gen:=KnotClosure.primitive param (round 0) (round 2)
  have sel:=DiscreteSupply.select rigid gen (exists_form gen pages) (presentation_from_bases bank)
    (seifertType_from_bases skew) realize large
    (fun J h=>by
      obtain ⟨W,d,F,pair,_,_,_,_,sign⟩:=CapOrientation.signed disks J
      let e:=(complementHomeomorph d.toHomeomorph (Homeomorph.refl _) pair).symm
      exact ⟨⟨W,F,e,sign⟩,KnotClosure.incompressible_of_pair d.toHomeomorph pair
        (peripheral (ends_of_truncation thin) (solid_openness domain) h)⟩)
    (geometric_group_facts isoms free)
  let make (g : ℕ) (hg : 3≤g) (J : Covered (round 0) (round 2)) : PortableFamily hg J := by
    let all:=(mapping g hg).laws orient
    let both:=SurfaceBanks.classify_with_reversal _ (mapping g hg).topological (cuts g hg) reverse
    have spans:=SurfaceSlit.Relative.transitivity strips (SurfaceSlit.slit_classification slits slitExtend)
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

include mapping cuts reverse strips slits slitExtend orient disks pages bank skew realize large domain thin rigid isoms free in
theorem theorem_1_1 : Theorem_1_1 :=
  (both mapping cuts reverse strips slits slitExtend orient disks pages bank skew realize large domain thin rigid isoms free).1

include mapping cuts reverse strips slits slitExtend orient disks pages bank skew realize large domain thin rigid isoms free in
theorem corollary_1_2 : Corollary_1_2 :=
  (both mapping cuts reverse strips slits slitExtend orient disks pages bank skew realize large domain thin rigid isoms free).2

end EmbeddedSurfaces.Geometry.PhaseVIII.Final
#print axioms EmbeddedSurfaces.Geometry.PhaseVIII.Final.theorem_1_1
#print axioms EmbeddedSurfaces.Geometry.PhaseVIII.Final.corollary_1_2
