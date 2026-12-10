import EmbeddedSurfaces.Geometry.SeedPageWords
import EmbeddedSurfaces.Geometry.SeedPageProjection

/-! The projected disk-dual paths freely generate the actual polygon page.
The whole crossing and the two access pieces retain their disk itinerary. -/
noncomputable section
open Set Topology OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.PageProjection
open RimIncidence ProductMarking
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four) (d : Fin g → ℝ)
    (hd : ∀ i,0<d i) (q : DiskAccess.outside p L d)

def freeBasis : FreeGroup (Fin g) ≃* Loops (Page g) (sourceProjection q.val) :=
  (DiskDual.freeBasis (DiskItinerary.toCut p L d hd q)).symm.trans
    (PageWords.projected (actual g) (BoundaryDual.inclusion q.val))

theorem freeBasis_of (i : Fin g) (z : Circle) :
    freeBasis p L d hd q (FreeGroup.of i) = toLoop (.mk (dualLoop p L d hd q i z)) := by
  let b := DiskItinerary.toCut p L d hd q
  have h : (DiskDual.freeBasis b).symm (FreeGroup.of i) = DiskDual.dual b i :=
    (DiskDual.freeBasis b).symm_apply_eq.mpr (DiskDual.freeBasis_dual b i).symm
  change PageWords.projected (actual g) (BoundaryDual.inclusion q.val) ((DiskDual.freeBasis b).symm _) = _
  rw [h,← DiskItinerary.inclusion_loop p L d hd q i z,PageWords.projected_apply]
  exact (onLoops_comp BoundaryDual.inclusion project q.val (toLoop (.mk (DiskItinerary.loop p L d hd q i z)))).symm

end EmbeddedSurfaces.Geometry.Seed.PageProjection
