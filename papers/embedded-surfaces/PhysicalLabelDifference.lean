import MeridianVIIBetween
import UnsignedSpectrum

/-! Distinguishing actual pairs, allowing independent choices of normal
orientation on their two final tubes. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History
open Labels RecognizedTower SurgerySpan RimIncidence
variable {X : ClosedOriented 4} {S S' : ClosedOriented 2}
  {I : Type} {labels : I→MarkedGroup.{0}} {knots : ∀ i,KnotDatum (labels i)}

/-- The data on one seed and the surface cuts needed for a physical run.
There is no terminal exterior, automorphism or spectral assumption. -/
structure MarkedRun (B : Embedded S X) (labels : I→MarkedGroup.{0}) (knots : ∀ i,KnotDatum (labels i)) where
  q : S.carrier
  n : B.NormalizedAt q
  faithful : Injective (B.push q)
  torsionFree : IsMulTorsionFree (Exterior B q)
  sites : List (MarkedSite labels knots q)
  head : BasedCurve S q
  clean : PowerTransport.Clean (Boundary.meridian B.tube.boundary q) (B.push q head.element)
  reflects : CurveRecovery.reflectsCyclicConjugates (B.push q) head.element
  first : ∀ M∈sites.head?,head.cls=M.site.coreCurve.cls
  linked : sites.IsChain MarkedSite.Linked
  fresh : (sites.map MarkedSite.label).Nodup

variable {B : Embedded S X} {B' : Embedded S' X} (R : MarkedRun B labels knots)
  (U : MarkedRun B' labels knots)
def MarkedRun.finalEmbedding := B.perform (R.sites.map MarkedSite.site)
def MarkedRun.finalNorm := B.normalized_history R.q (R.sites.map MarkedSite.site) R.n

/-- A newly occurring terminal label distinguishes this actual geometric
pair from a second actual history, even if a comparison reverses its
coordinate meridian. Both tests of absence are made in the second seed. -/
theorem MarkedRun.inequivalent (j : I) (atEnd : (R.sites.map MarkedSite.label).getLast?=some j)
    (distinct : DistinctLabels labels)
    (old : Absent (B'.state U.q U.n).toMarkedGroup (labels j))
    (oldRev : Absent (B'.state U.q U.n).toMarkedGroup (labels j).reversed)
    (separate : ∀ M∈U.sites,∀ e : (labels M.label).carrier ≃* (labels j).carrier,
      e (labels M.label).mark.meridian≠(labels j).mark.meridian ∧
      e (labels M.label).mark.meridian≠(labels j).mark.meridian⁻¹) :
    ¬TopologicallyEquivalent R.finalEmbedding.surfaceIn U.finalEmbedding.surfaceIn := by
  have pres:=(B.intrinsic_spectrum labels knots R.q R.n R.faithful R.torsionFree R.sites R.head R.clean R.reflects
    R.first R.linked R.fresh distinct).1 j atEnd
  have h:=ProductRecognition.nonmetabelian_of_not_solvable (knots j).nonsolvable
  have exc:=B'.foreign_label U.n U.faithful U.torsionFree U.sites U.head U.clean U.reflects U.first U.linked U.fresh
  have absent:=exc (labels j) h old (by intro M hM; rintro ⟨e,he⟩; exact (separate M hM e).1 he)
  have rev:=exc (labels j).reversed h oldRev (by intro M hM; rintro ⟨e,he⟩; exact (separate M hM e).2 he)
  rintro ⟨A,b,_,square⟩
  obtain ⟨rc,rpos,_⟩:=R.finalNorm
  obtain ⟨uc,upos,_⟩:=U.finalNorm
  obtain ⟨a,signed⟩:=MeridianBoundary.between R.finalEmbedding.surfaceIn U.finalEmbedding.surfaceIn
    R.finalEmbedding.tube U.finalEmbedding.tube A.val b square R.q U.q rc uc rpos upos
  exact signed_obstruction pres absent rev ⟨_,signed⟩

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.MarkedRun.inequivalent
