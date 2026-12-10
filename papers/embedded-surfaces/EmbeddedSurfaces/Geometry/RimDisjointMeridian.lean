import EmbeddedSurfaces.Paper.DiskSurgery
import EmbeddedSurfaces.Geometry.RimMeridian
import EmbeddedSurfaces.Topology.BasedNaturality

/-! Based transport of the signed meridian of an unused disk through a different
disk replacement. One path in the common outside supplies both basing paths. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold ContinuousMap
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Rim.DisjointMeridian
open RimIncidence OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

section Circle
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F)
  {k : LongArc} (s : Cutoff k)

/-- The signed circle of the old torus at external angle one. -/
def oldCircle : C(Circle, OpenComplement F.parametrization) :=
  (Cutoff.oldTorus c s).comp ((ContinuousMap.const Circle (1:Circle)).prodMk (ContinuousMap.id Circle))

theorem oldCircle_signed : meridian (oldCircle c s) 1 = Cutoff.oldMeridian c s := by
  let t := Cutoff.turn
  have a : edge 1 1 (toLoop (.mk ((Path.refl 1).prod t))) = (.ofAdd 1,1) :=
    Prod.ext Cutoff.winding_turn (winding (1:Circle)).map_one
  unfold meridian
  rw [← Cutoff.winding_turn,MulEquiv.symm_apply_apply]
  unfold Cutoff.oldMeridian Cutoff.oldEdge
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,← a,MulEquiv.symm_apply_apply]
  rfl

end Circle

section Basing
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Rebase the class at the end of a path to its start, with traversal order. -/
def atStart {x y : Y} (b : Path x y) (m : Loops Y y) : Loops Y x :=
  toLoop ((Path.Homotopic.Quotient.mk b) ▷ toPathClass m ▷ (Path.Homotopic.Quotient.mk b).symm)

theorem atStart_map (f : C(Y,Z)) {x y : Y} (b : Path x y) (m : Loops Y y) :
    onLoops f x (atStart b m) = atStart (b.map f.continuous) (onLoops f y m) := by
  apply toPathClass_injective
  change (toPathClass (atStart b m)).map f = _
  simp only [atStart,toPathClass_toLoop,map_trans,map_rev]
  rfl

end Basing

section Disjoint
variable {X : ClosedOriented 4} {F : SurfaceIn X} (ci cj : Coordinates F)
  {k n : LongArc} (s : Cutoff k) (t : Cutoff n) (D : Disjoint cj.block.target ci.block.target)
local notation "old" => oldCircle cj t

/-- The full parametrized normal circle of the second disk in the common outside. -/
def outsideCircle : C(Circle, ↥(ci.outside k s.radius)) := by
  have h (z : Circle) : (old z).val ∉ ci.closedBlock s.radius := fun hz =>
    Set.disjoint_left.mp D (cj.block.map_source (cj.block_source (1,0,t.d • (z:ℂ))))
      (ci.closedBlock_subset_target _ hz)
  refine ⟨fun z => ⟨⟨(old z).val, fun hm => (old z).property
    ((ci.ranges_agree_outside _ _ s.large s.bounded (h z)).mp hm)⟩,h z⟩,?_⟩
  exact ((continuous_subtype_val.comp (old).continuous).subtype_mk _).subtype_mk _

local notation "circleU" => outsideCircle ci cj s t D

theorem outsideCircle_old : (Cutoff.outsideIntoOld ci s).comp circleU = old := by
  apply ContinuousMap.ext; intro z; apply Subtype.ext; rfl

theorem outsideCircle_point (z : Circle) : (circleU z).val.val = cj.block (1,0,t.d • (z:ℂ)) := rfl

local instance : PathConnectedSpace (ci.outside k s.radius) := Cutoff.outsideConnected _ _
local instance : PathConnectedSpace (Cutoff.SliceExterior k) := k.complement_pathConnected

/-- A connector in the common outside. The equalities below hold for every choice. -/
def connector : Path (s.star ci).center (circleU 1) := PathConnectedSpace.somePath _ _

variable (b : Path (s.star ci).center (outsideCircle ci cj s t D 1))
local notation "incN" => (OAI.AlgebraicTopology.VanKampen.into (Coordinates.outside ci k s.radius))
local notation "incO" => Cutoff.outsideIntoOld ci s

/-- In the old full exterior the transported counterclockwise loop is the
actual meridian of disk j, rebased along the old image of the very same path. -/
theorem old_transport :
    Cutoff.outsideOldEquiv ci s (atStart b (meridian circleU 1)) =
      atStart (b.map (incO).continuous) (Cutoff.oldMeridian cj t) := by
  change onLoops incO _ _ = _
  rw [atStart_map,← oldCircle_signed]
  exact congrArg _ (onLoops_comp circleU incO 1 ((winding 1).symm (.ofAdd 1))).symm

/-- In the new full exterior the same outside element is represented by the
same parametrized circle and the new image of the common connector. -/
theorem new_transport :
    (s.star ci).fromU (atStart b (meridian circleU 1)) =
      atStart (b.map (incN).continuous) (meridian ((incN).comp circleU) 1) := by
  rw [show (s.star ci).fromU (atStart b (meridian circleU 1)) = onLoops incN (s.star ci).center (atStart b (meridian circleU 1)) from Cutoff.based_refl _ _ _,
    atStart_map]
  exact congrArg _ (onLoops_comp circleU incN 1 ((winding 1).symm (.ofAdd 1))).symm

/-- Under the actual disk-stage pushout, the new signed loop of the still
unused disk goes to the old vertex with its original marked meridian. -/
theorem diskGroup_meridian (hs : Cutoff.oldSlope ci s = 1) :
    Cutoff.diskGroup ci s hs
      (atStart (b.map (incN).continuous) (meridian ((incN).comp circleU) 1)) =
      Amalgam.left _ _ (atStart (b.map (incO).continuous) (Cutoff.oldMeridian cj t)) := by
  let w := atStart b (meridian circleU 1)
  have h : Cutoff.geometricPushout ci s ((s.star ci).fromU w) =
      Amalgam.left _ _ (Cutoff.outsideOldEquiv ci s w) :=
    TwoOpen.presentation_fromU _ _ _ _ _ _ _ _ _
  have hz (z : Zc) : Cutoff.oldEdge ci s (1,z) = 1 := by
    rw [Cutoff.old_edge_powers,hs]; simp
  let red := DiskReduction.equivalence (Cutoff.oldEdge ci s) (meridian s.normalCircle 1) hz
  have left (x : Cutoff.OldGroup ci s) : red (Amalgam.left _ _ x) = Amalgam.left _ _ x := by
    change DiskReduction.toDisk _ _ hz (Amalgam.left _ _ x) = _
    unfold DiskReduction.toDisk
    exact Amalgam.lift_left ..
  exact (congrArg (Cutoff.diskGroup ci s hs) (new_transport ci cj s t D b).symm).trans
    ((congrArg red h).trans ((left _).trans (congrArg (Amalgam.left _ _) (old_transport ci cj s t D b))))


end Disjoint
end EmbeddedSurfaces.Geometry.Rim.DisjointMeridian

#print axioms EmbeddedSurfaces.Geometry.Rim.DisjointMeridian.oldCircle_signed
#print axioms EmbeddedSurfaces.Geometry.Rim.DisjointMeridian.outsideCircle
#print axioms EmbeddedSurfaces.Geometry.Rim.DisjointMeridian.outsideCircle_old
#print axioms EmbeddedSurfaces.Geometry.Rim.DisjointMeridian.outsideCircle_point
#print axioms EmbeddedSurfaces.Geometry.Rim.DisjointMeridian.connector
#print axioms EmbeddedSurfaces.Geometry.Rim.DisjointMeridian.atStart_map
#print axioms EmbeddedSurfaces.Geometry.Rim.DisjointMeridian.old_transport
#print axioms EmbeddedSurfaces.Geometry.Rim.DisjointMeridian.new_transport
#print axioms EmbeddedSurfaces.Geometry.Rim.DisjointMeridian.diskGroup_meridian
