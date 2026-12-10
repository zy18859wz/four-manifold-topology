import EmbeddedSurfaces.Geometry.SeedDiskConnector

/-! Compatibility of actual signed meridians under each horizontal disk replacement. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Topology Manifold ContinuousMap
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Seed.DiskTransport
open DiskHistory DiskChart Rim RimIncidence Rim.DisjointMeridian OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

section Across
variable {X : ClosedOriented 4} {F : SurfaceIn X} (ci cj : Coordinates F)
  {k n : LongArc} (s : Cutoff k) (t : Cutoff n) (D : Disjoint cj.block.target ci.block.target)
  (hs : Cutoff.oldSlope ci s = 1)
local instance : PathConnectedSpace (ci.outside k s.radius) := Cutoff.outsideConnected _ _
local instance : PathConnectedSpace (Cutoff.SliceExterior k) := k.complement_pathConnected

/-- Across this disk step, every common basing carries the geometric loop
of the second disk to its marked class in the old factor of the pushout. -/
def PreservesOtherMeridian : Prop :=
  ∀ b : Path (s.star ci).center (outsideCircle ci cj s t D 1),
    Cutoff.diskGroup ci s hs
      (atStart (b.map (into (ci.outside k s.radius)).continuous)
        (meridian ((into (ci.outside k s.radius)).comp (outsideCircle ci cj s t D)) 1)) =
    Amalgam.left _ _ (atStart (b.map (Cutoff.outsideIntoOld ci s).continuous) (Cutoff.oldMeridian cj t))
private theorem preserves : PreservesOtherMeridian ci cj s t D hs :=
  fun b => diskGroup_meridian ci cj s t D b hs
end Across

variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (arcs : Fin g → LongArc) (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
  (l : List (Fin g)) (hl : l.Nodup) (i j : Fin g) (hi : i ∉ l) (hj : j ∉ l) (hne : j ≠ i)
  (s : Cutoff (arcs i)) (t : Cutoff (arcs j))

local notation "ci" => next p L arcs o v l hl i hi
local notation "cj" => next p L arcs o v l hl j hj

include hne in
theorem chart_disjoint : Disjoint (cj).block.target (ci).block.target :=
  disjoint_targets j p L hne
local notation "D" => chart_disjoint p L arcs o v l hl i j hi hj hne
local notation "circleU" => outsideCircle ci cj s t D
local notation "incN" => (OAI.AlgebraicTopology.VanKampen.into (Coordinates.outside ci (arcs i) s.radius))
local notation "incO" => Cutoff.outsideIntoOld ci s
local instance : PathConnectedSpace ((ci).outside (arcs i) s.radius) := Cutoff.outsideConnected _ _
local instance : PathConnectedSpace (Cutoff.SliceExterior (arcs i)) := (arcs i).complement_pathConnected
variable (b : Path (s.star (next p L arcs o v l hl i hi)).center
    (outsideCircle (next p L arcs o v l hl i hi) (next p L arcs o v l hl j hj) s t (chart_disjoint p L arcs o v l hl i j hi hj hne) 1))

/-- The stage is the actual recursively embedded surface, with disjoint blocks
proved from their affine coordinates. -/
theorem group_step_meridian : PreservesOtherMeridian ci cj s t D (slope p L arcs o v l hl i hi s) :=
  preserves ci cj s t D (slope p L arcs o v l hl i hi s)

/-- The identity in the ambient sphere, with the two expressions of the
updated parametrization identified by the verified geometric recursion. -/
def toNextStage : OpenComplement ((ci).replaceMap (arcs i)) ≃ₜ
    OpenComplement (stage p L arcs (l ++ [i])) :=
  Homeomorph.setCongr (congrArg (fun f : surface g → StandardSphere 4 => (range f)ᶜ)
    (next_map p L arcs o v l hl i hi))

def toNextMap : C(OpenComplement ((ci).replaceMap (arcs i)), OpenComplement (stage p L arcs (l ++ [i]))) :=
  ⟨toNextStage p L arcs o v l hl i hi, (toNextStage p L arcs o v l hl i hi).continuous⟩
local notation "update" => toNextMap p L arcs o v l hl i hi
include hl hi in
private theorem freshList : (l ++ [i]).Nodup :=
  List.nodup_append_comm.mpr (by simpa [hi] using hl)
include hj hne in
private theorem stillFresh : j ∉ (l ++ [i]) := by simp [hj,hne]
local notation "cj'" => next p L arcs o v (l ++ [i]) (freshList l hl i hi) j (stillFresh l i j hj hne)

/-- In the next history stage this same parametrized circle is exactly the
old torus circle of disk j for its own subsequent replacement. -/
theorem next_circle : (update).comp ((incN).comp circleU) = oldCircle cj' t := by
  apply ContinuousMap.ext; intro z; apply Subtype.ext; rfl

/-- Changing to the next history stage carries the re-based new loop to the
next disk's marked meridian along the mapped connector. -/
theorem next_marked :
    onLoops (update) ((incN) (s.star ci).center) (atStart (b.map (incN).continuous) (meridian ((incN).comp circleU) 1)) =
      atStart ((b.map (incN).continuous).map (update).continuous) (Cutoff.oldMeridian cj' t) := by
  rw [atStart_map,← oldCircle_signed]
  exact congrArg _ (onLoops_comp ((incN).comp circleU) (update) 1 ((winding 1).symm (.ofAdd 1))).symm

end EmbeddedSurfaces.Geometry.Seed.DiskTransport

#print axioms EmbeddedSurfaces.Geometry.Seed.DiskTransport.group_step_meridian
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskTransport.next_circle
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskTransport.next_marked
