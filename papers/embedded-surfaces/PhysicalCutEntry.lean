import PhysicalStepDiagram
import EmbeddedSurfaces.Geometry.RimSourceSlope

/-! Local based input for a geometric step along a standard cut. The chosen
physical site is independent of the incoming exterior and its recognition data. -/
noncomputable section
open Function Set OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
namespace EmbeddedSurfaces.Geometry.Rim.History
open RecognizedTower SurgerySpan NormalUpdate RimIncidence Amalgam RoofStep Cutoff
variable {S : ClosedOriented 2} {X : ClosedOriented 4} {I : Type}
variable (labels : I → MarkedGroup.{0}) (knots : ∀ i,KnotDatum (labels i))
    (q : S.carrier) (B : Embedded S X) (A : Site S) (e : Entry I (Loops S.carrier q))
local notation "c" => B.block A
local notation "s" => A.cutoff
local notation "kμ" => meridian (s).normalCircle 1
local notation "m" => oldEdge c s
local notation "j" => RimSurgery.knotEdge kμ
local notation "u₀" => Seed.BasedDiskGroup.toCenter s (A.framed.constantLongitude 1)

/-- Mark the two local factors and the HNN insertion in the common cut
presentation of the parameter surface, using the access path of this site. -/
structure CutSite where
  θ : Circle
  lead : Path q (entry c s θ)
  accessible : q∈access c s
  slope : sourceSlope c s θ lead=e.cut.curve
  knot : Loops _ ((s).normalCircle 1) ≃* (labels e.label).carrier
  positive : knot kμ=(labels e.label).mark.meridian
  sign : ℤˣ
  longitude : (knot u₀)^(sign:ℤ)=(knots e.label).longitude^(e.sign:ℤ)
  inserted : Inserted (surfaceCut e.cut.rank) e.cut.pres
    ((left m j).comp ((oldMark c s B.tube (B.aligned A) θ lead).symm.toMonoidHom.comp (B.push q)))
    ((normalMark c s B.tube A.framed (B.aligned A) θ lead accessible).toMonoidHom.comp ((B.next A).push q))
    ((right m j (u₀,1))^(sign:ℤ))

variable {labels knots q B A e}

theorem CutSite.next_mark (site : CutSite labels knots q B A e)
    {x : State.{0} (Loops S.carrier q)} (nx : Normalized x) (ready : Ready labels nx e)
    (n : B.NormalizedAt q) (V : Exterior B q ≃* x.carrier)
    (Vμ : V (Boundary.meridian B.tube.boundary q)=x.mark.meridian)
    (Vpush : ∀ p,V (B.push q p)=x.pushOff p) :
    ∃ E : Exterior (B.next A) q ≃* (entrySurgery labels knots ready).result.carrier,
      E (Boundary.meridian (B.next A).tube.boundary q)=(entrySurgery labels knots ready).result.mark.meridian ∧
      ∀ p,E ((B.next A).push q p)=(entrySurgery labels knots ready).result.pushOff p := by
  let D:=entryData labels nx e (knots e.label)
  letI:=nx.torsionFree
  letI:=(knots e.label).torsionFree
  have old : (oldMark c s B.tube (B.aligned A) site.θ site.lead) (oldSlope c s)=B.push q e.cut.curve :=
    (pushes_slope c s B.tube (B.aligned A) site.θ site.lead).trans (congrArg (B.push q) site.slope)
  exact B.next_diagram A q site.θ site.lead site.accessible D n e.cut
    (surfaceCut_disjoint e.cut.genus_pos) V site.knot Vμ ((congrArg V old).trans (Vpush e.cut.curve))
    Vpush site.positive site.sign site.longitude site.inserted
end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.CutSite.next_mark
