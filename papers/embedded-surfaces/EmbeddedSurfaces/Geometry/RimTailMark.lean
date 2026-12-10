import EmbeddedSurfaces.Geometry.RimDisjointMeridian

/-! The van Kampen meridian of a replacement is the based transport of the
actual positive-coordinate loop at the straight end of the inserted arc. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Rim.Cutoff
open DisjointMeridian RimIncidence OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
local instance : PathConnectedSpace (c.outside k s.radius) := outsideConnected c s
local instance : PathConnectedSpace (SliceExterior k) := k.complement_pathConnected

def tailPath := turn.map (((includeSlice (k:=k) c).comp s.tailCircle).continuous)
def tailTrack := (s.toTail.evalAt 1).map (includeSlice (k:=k) c).continuous

private theorem new_circle : newMeridian c s =
    onLoops (includeSlice (k:=k) c) (s.normalCircle 1) (meridian s.normalCircle 1) := by
  let g := toLoop (.mk ((Path.refl (1:Circle)).prod turn))
  have e : edge 1 1 g = (.ofAdd 1,1) := Prod.ext winding_turn (winding (1:Circle)).map_one
  unfold newMeridian edgeCoords
  rw [← e,MulEquiv.symm_trans_apply,MulEquiv.symm_apply_apply,MulEquiv.symm_symm]
  rw [normalCircle_meridian]
  have H1 (a : (s.star c).CenterGroup) : (s.star c).fromU a = onLoops (into (c.outside k s.radius)) (s.star c).center a := based_refl _ _ _
  have H2 (a : (s.star c).OverlapGroup () ()) : (s.star c).left () () a = onLoops ((s.star c).leftInclusion () ()) (s.localPoint c) a := based_refl _ _ _
  rw [H1,H2]
  rfl

theorem tail_based : atStart (tailTrack c s) (toLoop (.mk (tailPath c s))) = newMeridian c s := by
  have ht : atStart (s.toTail.evalAt 1) (toLoop (.mk (turn.map s.tailCircle.continuous))) =
      meridian s.normalCircle 1 := by
    rw [normalCircle_meridian]; apply toPathClass_injective
    let b := Path.Homotopic.Quotient.mk (s.toTail.evalAt 1)
    let m := Path.Homotopic.Quotient.mk (turn.map s.normalCircle.continuous)
    let n := Path.Homotopic.Quotient.mk (turn.map s.tailCircle.continuous)
    have h : m ▷ b = b ▷ n := Quotient.sound s.normal_to_tail_based
    change (b ▷ n ▷ b.symm) = m
    simpa [Path.Homotopic.Quotient.trans_assoc,rev_trans] using congrArg (fun a => a ▷ b.symm) h.symm
  rw [new_circle,← ht,atStart_map]; rfl

theorem tailPath_positive (hs : PositiveChart F.surface.orientation (s.tailSurfaceChart c))
    (hx : PositiveChart X.orientation (s.tailAmbientChart c)) :
    IsPositiveMeridian (c.replaceMap k) F.surface.orientation X.orientation (tailPath c s).toContinuousMap :=
  tail_positive s c hs hx
end EmbeddedSurfaces.Geometry.Rim.Cutoff
