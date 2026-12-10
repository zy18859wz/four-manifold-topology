import EmbeddedSurfaces.Paper.RimPresentation
import EmbeddedSurfaces.Geometry.RimConnected

/-! Identification of the old exterior and the marked pushout of the actual replacement. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Rim.Cutoff
open OAI.AlgebraicTopology.VanKampen RimIncidence ContinuousMap Set

def straightSlice : RimShell.Straight ≃ₜ SliceExterior straightArc where
  toFun p := ⟨p.val, fun ⟨t,h⟩ => p.property (congrArg Prod.snd h).symm⟩
  invFun p := ⟨p.val, fun h => p.property ⟨p.val.1, Prod.ext rfl h.symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The normal circle generates the old long-arc exterior via its actual inclusion. -/
def straightNormal (s : Cutoff straightArc) : HomotopyEquiv Circle (SliceExterior straightArc) :=
  ((RimShell.coreEquiv 0 s.d s.hd s.hd).trans RimShell.straightEquiv.toHomotopyEquiv).trans
    straightSlice.toHomotopyEquiv

instance : PathConnectedSpace (SliceExterior straightArc) :=
  connected_of_equiv (straightNormal (exists_for straightArc).some)

variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F)

theorem straight_incidence_bijective (s : Cutoff straightArc) [PathConnectedSpace (c.outside straightArc s.radius)] :
    Function.Bijective ((s.star c).right () ()) := by
  let E := loopEquiv (s.torusModel c) (1,1)
  let I := loopEquiv (c.insideHomeomorph straightArc).toHomotopyEquiv (1,s.normalCircle 1)
  let N := loopEquiv ((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr (straightNormal s)) (1,1)
  have he : (s.star c).right () () ∘ E = I ∘ N := funext (s.right_square c)
  exact (Function.Bijective.of_comp_iff _ E.bijective).mp (he.symm ▸ I.bijective.comp N.bijective)

def originalComplement : OpenComplement (c.replaceMap straightArc) ≃ₜ OpenComplement F.parametrization :=
  Homeomorph.setCongr (congrArg (fun f : F.surface.carrier → X.carrier => (Set.range f)ᶜ) c.straight_replacement)

variable {k : LongArc} (s : Cutoff k)

/-- The old full complement point at the positive real normal ray of the torus. -/
def oldTorus : C(Circle × Circle,OpenComplement F.parametrization) :=
  (originalComplement c : C(_, _)).comp
    ((into (c.outside straightArc s.radius ∩ c.inside straightArc)).comp (s.forStraight.torusModel c).toFun)

abbrev OldGroup := Loops (OpenComplement F.parametrization) (oldTorus c s (1,1))

def oldEdge : Zc × Zc →* OldGroup c s :=
  (onLoops (oldTorus c s) (1,1)).comp (edge 1 1).symm.toMonoidHom

/-- Meridian first, the constant-section parallel in the curve direction second. -/
def oldMeridian : OldGroup c s := oldEdge c s (.ofAdd 1,1)
def oldSlope : OldGroup c s := oldEdge c s (1,.ofAdd 1)

theorem old_commute : Commute (oldMeridian c s) (oldSlope c s) :=
  (Commute.all _ _).map (oldEdge c s)

theorem old_edge_powers (z : Zc × Zc) :
    oldEdge c s z = (oldMeridian c s) ^ z.1.toAdd * (oldSlope c s) ^ z.2.toAdd := by
  have he : z = ((Multiplicative.ofAdd 1, (1:Zc)) : Zc × Zc) ^ z.1.toAdd *
      (((1:Zc), Multiplicative.ofAdd 1) : Zc × Zc) ^ z.2.toAdd := by
    apply Prod.ext <;> simp <;> exact MonoidHom.apply_mint Zc (MonoidHom.id Zc) _
  conv_lhs => rw [he, map_mul, map_zpow, map_zpow]
  rfl

def outsideIntoOld : C(c.outside k s.radius, OpenComplement F.parametrization) :=
  (originalComplement c : C(_,_)).comp ((into (c.outside straightArc s.radius)).comp
    (c.outsideHomeomorph k s.radius s.large s.bounded : C(_,_)))

variable [PathConnectedSpace (c.outside k s.radius)] [PathConnectedSpace (SliceExterior k)]

/-- Induced by the identity on the common outside piece, followed by inclusion
into the original complement. No marked group isomorphism is assumed. -/
def outsideOldEquiv : (s.star c).CenterGroup ≃* OldGroup c s := by
  let H := c.outsideHomeomorph k s.radius s.large s.bounded
  letI : PathConnectedSpace (c.outside straightArc s.forStraight.radius) := connected_of_equiv H.toHomotopyEquiv
  let D := s.forStraight.star c
  let B := TwoOpen.oldInclusion D (straight_incidence_bijective c s.forStraight)
  let A := loopEquiv H.toHomotopyEquiv (s.star c).center
  let C := loopEquiv (originalComplement c).toHomotopyEquiv D.basepoint
  apply MulEquiv.ofBijective (onLoops (outsideIntoOld c s) (s.star c).center)
  have eqn : ∀ x, onLoops (outsideIntoOld c s) (s.star c).center x = C (B (A x)) := by
    intro x
    rw [show B (A x) = D.fromU (A x) from TwoOpen.oldInclusion_apply _ _ _]
    rw [show D.fromU (A x) = onLoops (into D.U) _ (A x) from based_refl _ _ _]
    exact (onLoops_comp _ _ _ _).trans (congrArg _ (onLoops_comp _ _ _ _))
  exact (funext eqn) ▸ C.bijective.comp (B.bijective.comp A.bijective)

set_option backward.isDefEq.respectTransparency false in
theorem old_incidence (p : (s.star c).OverlapGroup () ()) :
    outsideOldEquiv c s ((s.star c).left () () p) = oldEdge c s (s.edgeCoords c p) := by
  let E := loopEquiv (s.torusModel c) (1,1)
  obtain ⟨g,rfl⟩ := E.surjective p
  have left : (s.star c).left () () (E g) = onLoops ((s.star c).leftInclusion () ()) _ (E g) :=
    based_refl _ _ _
  rw [left]
  let f := (s.star c).leftInclusion () ()
  have hs : onLoops (outsideIntoOld c s) _ (onLoops f _ (E g)) = onLoops (oldTorus c s) (1,1) g := by
    exact (onLoops_comp f _ _ _).symm.trans (onLoops_comp (s.torusModel c).toFun _ _ _).symm
  refine hs.trans ?_
  exact congrArg (onLoops (oldTorus c s) (1,1)) ((edge 1 1).symm_apply_apply g).symm |>.trans
    (congrArg (fun x => oldEdge c s (edge 1 1 x)) (E.symm_apply_apply g).symm)

/-- The actual surgered exterior group is the explicit two-vertex pushout
using the old normal meridian and curve-direction parallel. -/
def geometricPushout : Loops (OpenComplement (c.replaceMap k)) (s.star c).basepoint ≃*
    Amalgam.GroupPushout (oldEdge c s) (RimSurgery.knotEdge (meridian s.normalCircle 1)) :=
  TwoOpen.presentation (s.star c) _ _ (outsideOldEquiv c s) (s.sideCoords c) (s.edgeCoords c)
    (old_incidence c s) (s.new_incidence c)

end EmbeddedSurfaces.Geometry.Rim.Cutoff

namespace EmbeddedSurfaces.Geometry.Rim.Cutoff
open OAI.AlgebraicTopology.VanKampen RimIncidence

variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
  [PathConnectedSpace (c.outside k s.radius)] [PathConnectedSpace (SliceExterior k)]

/-- The image in the whole replacement complement of the normal circle in the overlap. -/
def newMeridian :=
  (s.star c).fromU ((s.star c).left () () ((s.edgeCoords c).symm (.ofAdd 1,1)))

variable (a : Alexander.Marking (OldGroup c s))
  (b : Alexander.Marking (Loops (SliceExterior k) (s.normalCircle 1)))
  (ha : a.meridian = oldMeridian c s) (hb : b.meridian = meridian s.normalCircle 1)

include ha in
theorem marked_commute : Commute a.meridian (oldSlope c s) := ha ▸ old_commute c s

/-- The marked presentation for the smooth replacement. The two markings 
are on the old exterior and knot slice and use the computed coordinate meridians. -/
def markedPresentation : Loops (OpenComplement (c.replaceMap k)) (s.star c).basepoint ≃*
    Alexander.Rim.Pushout a b (oldSlope c s) (marked_commute c s a ha) :=
  TwoOpen.presentation (s.star c) _ _ (outsideOldEquiv c s) (s.sideCoords c) (s.edgeCoords c)
    (fun p => (old_incidence c s p).trans (by
      rw [old_edge_powers]
      change _ = a.meridian ^ ((s.edgeCoords c p).1.toAdd) * oldSlope c s ^ ((s.edgeCoords c p).2.toAdd)
      rw [ha]))
    (fun p => hb ▸ s.new_incidence c p)

theorem markedPresentation_meridian :
    markedPresentation c s a b ha hb (newMeridian c s) =
      (Alexander.Rim.marking a b (oldSlope c s) (marked_commute c s a ha)).meridian := by
  unfold markedPresentation newMeridian
  rw [TwoOpen.presentation_fromU, old_incidence, MulEquiv.apply_symm_apply]
  exact congrArg (Amalgam.left _ _) ha.symm

end EmbeddedSurfaces.Geometry.Rim.Cutoff
