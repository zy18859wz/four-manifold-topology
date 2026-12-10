import ArcMarkedHistory
import ArcMarkedCompactComparison
import EmbeddedSurfaces.Geometry.SeedEvenMeridianMark

/-! The label of a physical replacement is its actual based long-knot
group. The leaf comparison is the identity and the insertion sign is -1
for the supplied zero longitude. -/
noncomputable section
open Function Set Topology OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History
open RimIncidence RecognizedTower SurgerySpan
variable {S : ClosedOriented 2} (A : Site S)

def Site.groupLabel : MarkedGroup.{0} where
  carrier := Loops _ (A.cutoff.normalCircle 1)
  mark := ⟨A.marking.toMonoidHom.comp Group.Abelianization.of,
    meridian A.cutoff.normalCircle 1,A.positive⟩

def Site.knotLongitude : A.groupLabel.carrier :=
  Seed.BasedDiskGroup.toCenter A.cutoff (A.framed.constantLongitude 1)

/-- Classical local group properties of the one knot inserted at this site. -/
structure Site.KnotFacts : Prop where
  infinite : orderOf A.knotLongitude=0
  torsionFree : IsMulTorsionFree A.groupLabel.carrier
  centralizers : ∀ x : A.groupLabel.carrier,x≠1 → ∀ y z : A.groupLabel.carrier,
    Commute y x → Commute z x → Commute y z
  nonsolvable : ¬Group.IsSolvable A.groupLabel.carrier

def Site.knotDatum (H : A.KnotFacts) : KnotDatum A.groupLabel where
  longitude:=A.knotLongitude
  commutes:=(Seed.EvenMeridianMark.leaf_commutes A.cutoff A.framed).symm
  independent:=by
    intro n hn
    rintro ⟨j,eqn⟩
    change A.groupLabel.mark.meridian^j=A.knotLongitude^n at eqn
    have e:=congrArg A.groupLabel.mark.character eqn
    rw [map_zpow,map_zpow,A.groupLabel.mark.positive,show A.groupLabel.mark.character A.knotLongitude=1 from A.zeroLongitude,one_zpow] at e
    have hj : j=0 := by simpa using congrArg Multiplicative.toAdd e
    rw [hj,zpow_zero] at eqn
    exact hn ((injective_zpow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp H.infinite)) (eqn.symm.trans (zpow_zero _).symm))
  nullHomology:=by
    rw [←Group.Abelianization.ker_of]
    apply A.marking.injective
    exact A.zeroLongitude.trans A.marking.map_one.symm
  ab:=A.marking
  positive:=A.positive
  torsionFree:=H.torsionFree
  centralizers:=H.centralizers
  nonsolvable:=H.nonsolvable

namespace ArcMarked
variable {I : Type} (site : I → Site S) (fact : ∀ i,(site i).KnotFacts) (q : S.carrier)
  (i : I) (outside : q∉AnnularCut.removed (site i).cylinder (site i).cutoff.d)
  (a : Path (bank (site i) false) (bank (site i) true)) {r : ℕ}
  (mark : CompactComparison (site i) a r)

/-- Every marked leaf and both peripheral equalities are constructed.
Only compact surface coordinates and ordinary knot properties enter. -/
def CompactComparison.physicalPage (hr : r≠0) :
    PageSite (fun i=>(site i).groupLabel) (fun i=>(site i).knotDatum (fact i)) q where
  site:=site i
  outside:=outside
  connected:=connected_of_compact mark.map
  arc:=openSpan (site i) (connected_of_compact mark.map) a
  rank:=r
  positiveRank:=hr
  page:=mark.comparison
  label:=i
  sign:= -1
  leaf:=MulEquiv.refl _
  positive:=rfl
  longitude:=by change (site i).knotLongitude⁻¹=(site i).knotLongitude^(-1:ℤ); simp

end ArcMarked
end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Site.knotDatum
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CompactComparison.physicalPage
