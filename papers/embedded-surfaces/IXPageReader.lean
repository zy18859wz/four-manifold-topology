import IXArcPlacement
import EmbeddedSurfaces.Geometry.SeedOddBoundaryRetraction

/-! A circle-valued map reading both polygon banks with positive degree.
On the exceptional bank it is the actual identity in the marked clock. -/
noncomputable section
open Set Function Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.SurfaceBanks
open Rim Seed Seed.ProductMarking
open private id_degree from VIIIPairedCollars

def pageReader (r : ℕ) : C(Page (2*r+1),Circle) :=
  (VerticalSourceCore.oddAngle.symm : C(BoundaryCircles.Clock,Circle)).comp (OddBoundaryRetraction.detect r)

theorem pageReader_exceptional (r : ℕ) : (pageReader r).comp (model r false)=.id Circle := by
  ext z : 1
  change VerticalSourceCore.oddAngle.symm (OddBoundaryRetraction.detect r
    (VerticalAnnuli.boundary (2*r+1) (by omega) (VerticalAnnuli.second r,VerticalSourceCore.oddAngle z)).val)=z
  rw [VerticalSourceCore.exceptional_circle,OddBoundaryRetraction.left_inverse,Homeomorph.symm_apply_apply]

theorem pageReader_degree (r : ℕ) (b : Bool) :
    signedDegree ((pageReader r).comp (model r b))=.ofAdd 1 := by
  have first : signedDegree ((pageReader r).comp (model r false))=.ofAdd 1 := (pageReader_exceptional r) ▸ id_degree
  cases b
  · exact first
  · exact (model_degrees r (pageReader r)).symm.trans first
end EmbeddedSurfaces.Geometry.SurfaceBanks
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.pageReader_exceptional
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.pageReader_degree
