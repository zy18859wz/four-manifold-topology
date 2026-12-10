import IXMapping
import IXUnknot
import IXSilverQuotient
import IXHyperMobius
import IXSurfaceModelReversal
import VIIIFinal

/-! Assembly for the actual embedded family using Silver–Whitten's full module. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace EmbeddedSurfaces.Geometry.PhaseIX
open PhaseVIII KnotChoice KnotChoice.Kleinian KnotChoice.SeifertGeometry ConditionalSphere
open Rim Rim.History Seed Seed.FillTransport ProductChartTurn
open private arbitrary_ambient sphere from VIIIHyperbolicAssembly

theorem simultaneous
    (laws : ∀ g (hg : 3≤g), SurfaceLaws g hg)
    (cut : ∀ g (hg : 3≤g), CompactArcClassification (parameter g hg))
    (orient : FundamentalClassTheorem) (disks : PalaisArc.Disks)
    (domain : InvarianceOfDomain) (thin : TruncatedCusp)
    (rigid : DiscreteRigidity) (isoms : GeneralIsometryGroup) (free : FreeSubgroup)
    (supply : SilverWhitten.QuotientRealization) :
    Theorem_1_1 ∧ Corollary_1_2 := by
  have sel := SilverWhitten.select rigid (SilverWhitten.realization_of_quotient rigid.mostow supply)
    (Unknot.covered disks)
    (fun J h=>by
      obtain ⟨W,d,F,pair,_,_,_,_,sign⟩:=CapOrientation.signed disks J
      let e:=(complementHomeomorph d.toHomeomorph (Homeomorph.refl _) pair).symm
      exact ⟨⟨W,F,e,sign⟩,KnotClosure.incompressible_of_pair d.toHomeomorph pair
        (peripheral (ends_of_truncation thin) (solid_openness domain) h)⟩)
    (geometric_group_facts isoms free)
  let make (g : ℕ) (hg : 3≤g) (K : ClassicalKnot) :
      ∃ J : Covered (round 0) (round 2), J.knot=K ∧ Nonempty (PortableFamily hg J) := by
    obtain ⟨J,eqK,s⟩:=sel K
    exact ⟨J,eqK,⟨DiscreteSupply.portable hg ⟨laws g hg,cut g hg⟩ J s⟩⟩
  constructor
  · intro g hg K
    obtain ⟨J,eqK,⟨family⟩⟩:=make g hg K
    refine ⟨round 3,round_positive 3,?_⟩
    rw [←eqK]
    exact sphere hg (laws g hg) J (round_positive 0) (round_positive 2) (round 3)
      (LocalOrientation.chartBasis _ _) family
  · intro X conn g hg K
    let :=conn
    obtain ⟨J,eqK,⟨family⟩⟩:=make g hg K
    rw [←eqK]
    exact arbitrary_ambient hg (laws g hg) J (round_positive 0) (round_positive 2) X
      (LocalOrientation.chartBasis _ _) (localization orient X) family
end EmbeddedSurfaces.Geometry.PhaseIX
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.simultaneous
