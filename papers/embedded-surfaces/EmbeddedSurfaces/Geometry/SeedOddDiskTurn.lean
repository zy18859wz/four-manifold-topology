import EmbeddedSurfaces.Geometry.SeedOddProductDisk
import EmbeddedSurfaces.Topology.FourEdgeCircle
import EmbeddedSurfaces.Geometry.SeedVerticalSourceCore

/-! A signed parametrization of the boundary of the odd product disk.
The positive parameter starts at the southern upper basepoint and follows
the specified physical four-piece itinerary, with its original timing. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
namespace EmbeddedSurfaces.Geometry.Seed.OddDiskTurn
open RimIncidence ProductMarking PageBoundary
attribute [local irreducible] ProductMarking.actual Seed.level Seed.surface
variable (r : ℕ)
local notation "g" => 2*r+1
private def top := (OddAccess.beta r).map (Horizontal.upper g).continuous
private def bottom := ((OddAccess.beta r).map (Horizontal.lower g).continuous).symm
private def coords (x : surface g) := (surfaceEquiv g x).val
private theorem stamps (t : unitInterval) :
    coords r (top r t)=(OddAccess.beta r t,1) ∧
    coords r (OddAccess.down r t)=(OddAccess.beta r 1,unitInterval.symm t) ∧
    coords r (bottom r t)=(OddAccess.beta r (unitInterval.symm t),0) ∧
    coords r (Horizontal.lambda g t)=(OddAccess.beta r 0,unitInterval.symm t) := by
  rw [Path.target,Path.source]
  exact ⟨(actual g).apply_symm_apply _,(actual g).apply_symm_apply _,
    (actual g).apply_symm_apply _,(actual g).apply_symm_apply _⟩

private theorem eq_params {t u v w : unitInterval} {x y : surface g}
    (a : coords r x=(OddAccess.beta r t,v)) (b : coords r y=(OddAccess.beta r u,w)) (e : x=y) : t=u ∧ v=w := by
  have h:=a.symm.trans ((congrArg (coords r) e).trans b)
  exact ⟨OddAccess.injective r (congrArg Prod.fst h),congrArg Prod.snd h⟩

private theorem clock_embedding : IsEmbedding (FourEdgeCircle.turn (OddProductDisk.circuit r)) := by
  let A:=top r
  let B:=OddAccess.down r
  let C:=bottom r
  let D:=Horizontal.lambda g
  have ai : Injective A := (Horizontal.pages_embedded g).1.injective.comp (OddAccess.injective r)
  have ci : Injective C := ((Horizontal.pages_embedded g).2.injective.comp (OddAccess.injective r)).comp unitInterval.symm_involutive.injective
  have bi : Injective B := fun t u e => unitInterval.symm_inj.mp (eq_params r (stamps r t).2.1 (stamps r u).2.1 e).2
  have di : Injective D := fun t u e => unitInterval.symm_inj.mp (eq_params r (stamps r t).2.2.2 (stamps r u).2.2.2 e).2
  have bc (t u : unitInterval) (e : B t=C u) : t=1 ∧ u=0 := by
    obtain ⟨x,y⟩:=eq_params r (stamps r t).2.1 (stamps r u).2.2.1 e
    exact ⟨unitInterval.symm_eq_zero.mp y,unitInterval.symm_eq_one.mp x.symm⟩
  have abc (t u : unitInterval) (e : A t=B.trans C u) : t=1 ∧ u=0 := by
    rw [Path.trans_apply] at e
    split_ifs at e with h
    · obtain ⟨x,y⟩:=eq_params r (stamps r t).1 (stamps r _).2.1 e
      have z:=congrArg Subtype.val (unitInterval.symm_eq_one.mp y.symm)
      change 2*u.val=0 at z
      exact ⟨x,Subtype.ext (show u.val=0 by linarith)⟩
    · exact (one_ne_zero (eq_params r (stamps r t).1 (stamps r _).2.2.1 e).2).elim
  apply FourEdgeCircle.simple (A.trans (B.trans C)) D (FourEdgeCircle.join ai (FourEdgeCircle.join bi ci bc) abc) di
  intro t u e
  rw [Path.trans_apply] at e
  split_ifs at e with h
  · obtain ⟨x,y⟩:=eq_params r (stamps r _).1 (stamps r u).2.2.2 e
    have z:=congrArg Subtype.val x; change 2*t.val=0 at z
    exact Or.inl ⟨Subtype.ext (show t.val=0 by linarith),unitInterval.symm_eq_one.mp y.symm⟩
  · rw [Path.trans_apply] at e
    split_ifs at e with h'
    · exact (one_ne_zero (eq_params r (stamps r _).2.1 (stamps r u).2.2.2 e).1).elim
    · obtain ⟨x,y⟩:=eq_params r (stamps r _).2.2.1 (stamps r u).2.2.2 e
      have z:=congrArg Subtype.val (unitInterval.symm_eq_zero.mp x)
      change 2*(2*t.val-1)-1=1 at z
      exact Or.inr ⟨Subtype.ext (show t.val=1 by linarith),unitInterval.symm_eq_zero.mp y.symm⟩

def boundary : C(Circle,surface g) :=
  (FourEdgeCircle.turn (OddProductDisk.circuit r)).comp (angleEquiv.symm : C(Circle,AddCircle (1:ℝ)))

/-- The ordinary positive complex turn traces every point of the requested
four paths in order, including their prescribed parametrization. -/
theorem positive_turn (t : unitInterval) : boundary r (Rim.Cutoff.turn t)=OddProductDisk.circuit r t := by
  have eqn : angleEquiv.symm (Rim.Cutoff.turn t)=(t.val : AddCircle (1:ℝ)) := by
    apply angleEquiv.injective
    rw [Homeomorph.apply_symm_apply]
    simp [angleEquiv,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Rim.Cutoff.turn]
  exact (congrArg (FourEdgeCircle.turn (OddProductDisk.circuit r)) eqn).trans (FourEdgeCircle.turn_at _ _)

theorem base : boundary r 1=Horizontal.upper g (south g) := by simpa using positive_turn r 0

theorem based : (Rim.Cutoff.turn.map (boundary r).continuous).cast (base r).symm (base r).symm = OddProductDisk.circuit r :=
  Path.ext (funext (positive_turn r))

theorem exact_boundary : IsEmbedding (boundary r) ∧ range (boundary r)=range (OddProductDisk.circle r) := by
  refine ⟨(clock_embedding r).comp angleEquiv.symm.isEmbedding,?_⟩
  rw [←OddProductDisk.circuit_range]
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    let h:=angleEquiv.symm z
    let q:=AddCircle.equivIco (1:ℝ) 0 h
    let t : unitInterval:=⟨q.val,q.2.1,by simpa [q] using q.2.2.le⟩
    have e : (t.val : AddCircle (1:ℝ))=h := AddCircle.coe_equivIco (p:=(1:ℝ)) (a:=0) (y:=h)
    exact ⟨t,(FourEdgeCircle.turn_at (OddProductDisk.circuit r) t).symm.trans (congrArg (FourEdgeCircle.turn _) e)⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨Rim.Cutoff.turn t,positive_turn r t⟩
end EmbeddedSurfaces.Geometry.Seed.OddDiskTurn
#print axioms EmbeddedSurfaces.Geometry.Seed.OddDiskTurn.positive_turn
#print axioms EmbeddedSurfaces.Geometry.Seed.OddDiskTurn.based
#print axioms EmbeddedSurfaces.Geometry.Seed.OddDiskTurn.exact_boundary
