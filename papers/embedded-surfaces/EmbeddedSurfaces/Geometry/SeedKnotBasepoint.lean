import EmbeddedSurfaces.Geometry.SeedDiskWhiskers
import EmbeddedSurfaces.Geometry.RimDiskRoofStep

/-! Exact change of basepoint between the central overlap used in van Kampen
and the positive exit of an annular traversal. -/
noncomputable section
open Set Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.BasedDiskGroup
open Rim RimIncidence OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
variable {k : LongArc} (s : Cutoff k)

private def slide : s.normalCircle.Homotopy (FramedTube.endCircle s) :=
  (ContinuousMap.Homotopy.refl s.shellInclusion).comp (s.sweepShell 0 s.d)

/-- Follow the actual positive radial shell from axial coordinate 0 to d. -/
def toCenter : Loops _ (FramedTube.endCircle s 1) ≃* Loops _ (s.normalCircle 1) :=
  RoofStep.rebase ((slide s).evalAt 1)

theorem toCenter_meridian :
    toCenter s (meridian (FramedTube.endCircle s) 1) = meridian s.normalCircle 1 := by
  let H := slide s
  let x := (winding (1:Circle)).symm (.ofAdd 1)
  let t := Path.Homotopic.Quotient.mk (H.evalAt 1)
  have h : (toPathClass x).map s.normalCircle ▷ t = t ▷ (toPathClass x).map (FramedTube.endCircle s) :=
    (FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality (toPathClass x)
  apply toPathClass_injective
  change t ▷ (toPathClass x).map (FramedTube.endCircle s) ▷ t.symm = (toPathClass x).map s.normalCircle
  rw [← Path.Homotopic.Quotient.trans_assoc,← h,Path.Homotopic.Quotient.trans_assoc]; simp

variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (arcs : Fin g → LongArc) (ss : ∀ i, Cutoff (arcs i))
private def towards (i : Fin g) (z : Circle) : Path (z,(0:ℝ)) (z,(ss i).d) where
  toFun t := (z, (1-t.val)*0+t.val*(ss i).d)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem exit_to_center (i : Fin g) (z : Circle) (x : Loops _ (FramedTube.endCircle (ss i) 1)) :
    DiskWhiskers.knotMap p L arcs ss i z (ss i).d x =
      DiskWhiskers.knotMap p L arcs ss i z 0 (toCenter (ss i) x) := by
  let J := DiskWhiskers.sliceMap p L arcs i z
  let W := DiskWhiskers.whiskers p L arcs ss i
  let o := Path.Homotopic.Quotient.mk (W.evalAt (z,0))
  let d := Path.Homotopic.Quotient.mk (W.evalAt (z,(ss i).d))
  let a := Path.Homotopic.Quotient.mk ((slide (ss i)).evalAt 1)
  have h : o ▷ a.map J = d := DiskWhiskers.shell_track p L arcs ss i (towards arcs ss i z)
  apply toPathClass_injective
  change d ▷ (toPathClass x).map J ▷ d.symm = o ▷ (a ▷ toPathClass x ▷ a.symm).map J ▷ o.symm
  rw [← h]
  simp [map_trans,map_rev,Path.Homotopic.Quotient.trans_assoc]

end EmbeddedSurfaces.Geometry.Seed.BasedDiskGroup

#print axioms EmbeddedSurfaces.Geometry.Seed.BasedDiskGroup.toCenter_meridian
#print axioms EmbeddedSurfaces.Geometry.Seed.BasedDiskGroup.exit_to_center
