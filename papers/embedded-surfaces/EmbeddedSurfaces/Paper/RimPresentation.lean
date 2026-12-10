import EmbeddedSurfaces.Geometry.RimExterior
import EmbeddedSurfaces.Topology.RimShell

/-! The marked incidence diagram of the two open subsets of the smooth replacement. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Rim
open OAI.AlgebraicTopology.VanKampen RimIncidence ContinuousMap
open Set

/-- A radius bounding the change in both the arc and its image. -/
structure Cutoff (k : LongArc) where
  radius : ℝ
  large : 1 ≤ radius
  bounded : ∀ t, |t| ≤ 1 → ‖k.arc t‖ ≤ radius

namespace Cutoff
variable {k : LongArc} (s : Cutoff k)

theorem exists_for (k : LongArc) : Nonempty (Cutoff k) := by
  obtain ⟨R,hR,hk⟩ := k.exists_cutoff
  exact ⟨⟨R,hR.le,fun t ht => (hk t ht).le⟩⟩

def forStraight : Cutoff straightArc where
  radius := s.radius
  large := s.large
  bounded t ht := by simpa [straightArc, straight, Prod.norm_def, Real.norm_eq_abs] using ht.trans s.large

abbrev SliceExterior (k : LongArc) := ((range k.arc)ᶜ : Set Slice)

def d : ℝ := s.radius + 1
theorem hd : 0 < s.d := by dsimp [d]; linarith [s.large]
theorem hr : s.radius < s.d := by dsimp [d]; linarith

def shellCore := RimShell.coreEquiv s.radius s.d s.hd s.hr

/-- Map of the outer shell into the exterior of the actual long arc. -/
def shellInclusion : C(RimShell.Shell s.radius, SliceExterior k) :=
  ⟨fun p => ⟨p.val,(k.off_axis_iff s.large s.bounded p.property.2).2 p.property.1⟩, by fun_prop⟩

/-- A turn in the positive normal complex plane at constant longitudinal coordinate. -/
def normalCircle : C(Circle, SliceExterior k) := s.shellInclusion.comp s.shellCore.toFun

/-- The two-torus mapped by the ambient chart into the actual overlap. -/
def torusModel {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) :
    HomotopyEquiv (Circle × Circle) (↥(c.outside k s.radius ∩ c.inside k)) :=
  ((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr s.shellCore).trans
    (c.overlapHomeomorph k s.radius s.large s.bounded).toHomotopyEquiv

variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F)
abbrev localPoint := s.torusModel c (1,1)

theorem connected_of_equiv {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [PathConnectedSpace A] (e : HomotopyEquiv A B) : PathConnectedSpace B := by
  refine ⟨⟨e (Classical.arbitrary A)⟩, fun x y => ?_⟩
  let p := e.right_inv.some
  exact ⟨((p.evalAt x).symm.trans (((PathConnectedSpace.somePath (e.invFun x) (e.invFun y)).map
    e.toFun.continuous).trans (p.evalAt y)))⟩

def star [PathConnectedSpace (c.outside k s.radius)] [PathConnectedSpace (SliceExterior k)] :
    StarCover Unit Unit (OpenComplement (c.replaceMap k)) := by
  letI : PathConnectedSpace (c.inside k) := connected_of_equiv (c.insideHomeomorph k).toHomotopyEquiv
  letI : PathConnectedSpace ↥(c.outside k s.radius ∩ c.inside k) := connected_of_equiv (s.torusModel c)
  exact TwoOpen.basedCover _ _ (c.outside_open k s.radius) (c.inside_open k) (c.cover k s.radius) (s.localPoint c)

variable [PathConnectedSpace (c.outside k s.radius)] [PathConnectedSpace (SliceExterior k)]

/-- Coordinates on the actual overlap and on the knot vertex, at the same ambient point. -/
def edgeCoords : (s.star c).OverlapGroup () () ≃* Zc × Zc :=
  (loopEquiv (s.torusModel c) (1,1)).symm.trans (edge 1 1)

def sideCoords : (s.star c).SideGroup () ≃* Loops (SliceExterior k) (s.normalCircle 1) × Zc :=
  (loopEquiv (c.insideHomeomorph k).toHomotopyEquiv (1,s.normalCircle 1)).symm.trans
    (side 1 (s.normalCircle 1))

theorem based_refl {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) (x : A) (p : Loops A x) :
    mapBasedLoops f (.refl (f x)) p = onLoops f x p := by
  apply toPathClass_injective
  simp [onLoops]
  rfl

theorem right_square (g : Loops (Circle × Circle) (1,1)) :
    (s.star c).right () () (loopEquiv (s.torusModel c) (1,1) g) =
      loopEquiv (c.insideHomeomorph k).toHomotopyEquiv (1,s.normalCircle 1)
        (onLoops ((ContinuousMap.id Circle).prodMap s.normalCircle) (1,1) g) := by
  let E := s.torusModel c
  let I := (c.insideHomeomorph k).toHomotopyEquiv
  let q := (s.star c).rightInclusion () ()
  refine (based_refl q _ _).trans ?_
  exact (onLoops_comp E.toFun q (1,1) g).symm.trans
    (onLoops_comp ((ContinuousMap.id Circle).prodMap s.normalCircle) I.toFun (1,1) g)

set_option backward.isDefEq.respectTransparency false in
/-- Both generators of the new incidence map are computed from genuine
coordinate loops, with the meridian first and external-circle slope second. -/
theorem new_incidence (p : (s.star c).OverlapGroup () ()) :
    s.sideCoords c ((s.star c).right () () p) =
      RimSurgery.knotEdge (meridian s.normalCircle 1) (s.edgeCoords c p) := by
  obtain ⟨g, rfl⟩ := (loopEquiv (s.torusModel c) (1,1)).surjective p
  rw [right_square]
  let I := loopEquiv (c.insideHomeomorph k).toHomotopyEquiv (1,s.normalCircle 1)
  let E := loopEquiv (s.torusModel c) (1,1)
  exact (congrArg (side 1 (s.normalCircle 1)) (I.symm_apply_apply _)).trans
    ((product_inclusion s.normalCircle 1 1 g).trans
      (congrArg (fun q => RimSurgery.knotEdge (meridian s.normalCircle 1) (edge 1 1 q))
        (E.symm_apply_apply g).symm))

/-- The map from the ordered edge to the outside of the surgery, induced by inclusion. -/
def outsideEdge : Zc × Zc →* (s.star c).CenterGroup :=
  ((s.star c).left () ()).comp (s.edgeCoords c).symm.toMonoidHom

/-- van Kampen for the complement of the constructed replacement, with the
new peripheral map in meridian/slope coordinates. -/
def presentationOutside : Loops (OpenComplement (c.replaceMap k)) (s.star c).basepoint ≃*
    Amalgam.GroupPushout (s.outsideEdge c) (RimSurgery.knotEdge (meridian s.normalCircle 1)) :=
  TwoOpen.presentation (s.star c) _ _ (MulEquiv.refl _) (s.sideCoords c) (s.edgeCoords c)
    (fun x => by simp [outsideEdge]) (s.new_incidence c)

end Cutoff
end EmbeddedSurfaces.Geometry.Rim
