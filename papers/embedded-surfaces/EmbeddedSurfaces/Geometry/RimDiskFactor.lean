import EmbeddedSurfaces.Geometry.RimDisjointMeridian
import EmbeddedSurfaces.Paper.ExteriorRetraction

/-! On both geometric inclusions, the meridional disk-surgery presentation
is exactly the corresponding vertex homomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Topology
namespace EmbeddedSurfaces.Geometry.Rim.Cutoff
open RimIncidence OAI.AlgebraicTopology.VanKampen Amalgam
open scoped OAI.AlgebraicTopology.VanKampen
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
local instance : PathConnectedSpace (c.outside k s.radius) := outsideConnected c s
local instance : PathConnectedSpace (SliceExterior k) := k.complement_pathConnected

private theorem on_side (a : (s.star c).SideGroup ()) :
    (s.star c).fromV () a = onLoops (into (c.inside k)) ((s.star c).sideBasepoint ()) a := by
  have h : (s.star c).connectingPath () (s.star c).preferred = .refl _ := by
    simp [star,TwoOpen.basedCover,StarCover.connectingPath]
  unfold StarCover.fromV
  rw [h]
  exact based_refl (into (c.inside k)) ((s.star c).sideBasepoint ()) a

private def sliceProd : C(SliceExterior k,Circle × SliceExterior k) :=
  (ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)

private theorem const_one {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (z : Z) (y : Y)
    (a : Loops Y y) : onLoops (ContinuousMap.const _ z) y a = 1 := by
  let f := ContinuousMap.const Y (() : Unit)
  let g := ContinuousMap.const Unit z
  change onLoops (g.comp f) y a = _
  rw [onLoops_comp,Subsingleton.elim (onLoops f y a) 1,map_one]

private theorem slice_coords (x : Loops _ (s.normalCircle 1)) :
    side 1 (s.normalCircle 1) (onLoops sliceProd (s.normalCircle 1) x) = (x,1) := by
  apply Prod.ext
  · change onLoops ContinuousMap.snd _ (onLoops sliceProd _ x) = x
    rw [←onLoops_comp]
    apply toPathClass_injective
    change (toPathClass x).map (ContinuousMap.id _) = toPathClass x
    generalize toPathClass x = v
    induction v using Path.Homotopic.Quotient.ind with | mk v => rfl
  · change winding 1 (onLoops ContinuousMap.fst _ (onLoops sliceProd _ x)) = 1
    rw [←onLoops_comp]
    change winding 1 (onLoops (ContinuousMap.const _ 1) _ x) = 1
    rw [const_one,map_one]

theorem includeSlice_eq (x : Loops _ (s.normalCircle 1)) :
    onLoops (includeSlice (k := k) c) (s.normalCircle 1) x = fromKnot c s x := by
  let e := (c.insideHomeomorph k).toHomotopyEquiv
  let y := loopEquiv e (1,s.normalCircle 1) (onLoops sliceProd _ x)
  have hc : s.sideCoords c y = (x,1) := by
    change side _ _ ((loopEquiv e _).symm ((loopEquiv e _) _)) = _
    rw [MulEquiv.symm_apply_apply]
    exact slice_coords s x
  rw [fromKnot,←hc,MulEquiv.symm_apply_apply,on_side]
  change onLoops ((into (c.inside k)).comp (e.toFun.comp sliceProd)) _ x =
    onLoops (into (c.inside k)) _ (onLoops e.toFun _ (onLoops sliceProd _ x))
  rw [onLoops_comp,onLoops_comp]
  rfl

theorem diskGroup_right (hs : oldSlope c s = 1) (x : Loops _ (s.normalCircle 1)) :
    diskGroup c s hs (onLoops (includeSlice (k := k) c) (s.normalCircle 1) x) =
      Amalgam.right _ _ x := by
  rw [includeSlice_eq]
  have h : geometricPushout c s (fromKnot c s x) = right _ _ (x,1) := by
    unfold geometricPushout fromKnot
    rw [TwoOpen.presentation_fromV,MulEquiv.apply_symm_apply]
  have hz (z : Zc) : oldEdge c s (1,z) = 1 := by rw [old_edge_powers,hs]; simp
  let red := DiskReduction.equivalence (oldEdge c s) (meridian s.normalCircle 1) hz
  refine (congrArg red h).trans ?_
  change DiskReduction.toDisk _ _ hz (right _ _ (x,1)) = _
  unfold DiskReduction.toDisk
  exact lift_right ..

theorem diskGroup_outside (hs : oldSlope c s = 1) (x : (s.star c).CenterGroup) :
    diskGroup c s hs (onLoops (into (c.outside k s.radius)) (s.star c).center x) =
      left _ _ (onLoops (outsideIntoOld c s) (s.star c).center x) := by
  have h : geometricPushout c s ((s.star c).fromU x) = left _ _ (outsideOldEquiv c s x) :=
    TwoOpen.presentation_fromU _ _ _ _ _ _ _ _ _
  have hz (z : Zc) : oldEdge c s (1,z) = 1 := by rw [old_edge_powers,hs]; simp
  let red := DiskReduction.equivalence (oldEdge c s) (meridian s.normalCircle 1) hz
  rw [show onLoops (into (c.outside k s.radius)) (s.star c).center x =
      (s.star c).fromU x from (based_refl _ _ _).symm]
  refine (congrArg red h).trans ?_
  change DiskReduction.toDisk _ _ hz (left _ _ (outsideOldEquiv c s x)) = _
  unfold DiskReduction.toDisk
  exact lift_left ..

end EmbeddedSurfaces.Geometry.Rim.Cutoff
