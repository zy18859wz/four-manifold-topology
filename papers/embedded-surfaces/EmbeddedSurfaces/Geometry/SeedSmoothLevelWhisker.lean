import EmbeddedSurfaces.Geometry.SeedOddMarkedRoute
import EmbeddedSurfaces.Geometry.RimSourceSlope

/-! Add the same marked page access on both sides of the exceptional crossing.
Its conjugation and the relative class of the whole route are kept based. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 700000
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.VerticalWhisker
open Rim Rim.Cutoff Rim.RoofStep Rim.NormalUpdate RimIncidence
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
theorem slope {u v : F.surface.carrier} (p : Path u v) (θ : Circle) (a : Path v (entry c s θ)) :
    sourceSlope c s θ (p.trans a)=rebase p (sourceSlope c s θ a) := by
  apply toPathClass_injective
  simp [sourceSlope,sourceReference,rebase,DisjointMeridian.atStart,Path.Homotopic.Quotient.trans_assoc]

theorem route_class {u v y z : F.surface.carrier} (p : Path u v) (θ : Circle) (a : Path v (entry c s θ))
    (b : Path (exitPoint c s θ) y) (q : Path y z) :
    Path.Homotopic.Quotient.mk (route c s θ (p.trans a) (b.trans q))=
      .mk p ▷ .mk (route c s θ a b) ▷ .mk q := by
  simp [route,Path.Homotopic.Quotient.trans_assoc]

theorem stay {Y : Type} [TopologicalSpace Y] {u v w : Y} {a : Path u v} {b : Path v w} {P : Set Y}
    (h : ∀t,a t∈P) (k : ∀t,b t∈P) (t : unitInterval) : a.trans b t∈P := by
  rw [Path.trans_apply]; split_ifs <;> first | apply h | apply k

theorem route_stay {u v y z : F.surface.carrier} (p : Path u v) (θ : Circle) (a : Path v (entry c s θ))
    (b : Path (exitPoint c s θ) y) (q : Path y z) {P : Set F.surface.carrier}
    (hp : ∀ t, p t∈P) (ha : ∀t,a t∈P) (hc : ∀t,crossing c s θ t∈P) (hb : ∀t,b t∈P) (hq : ∀t,q t∈P) :
    ∀t,route c s θ (p.trans a) (b.trans q) t∈P := stay (stay hp ha) (stay hc (stay hb hq))

open ProductMarking PageBoundary VerticalSourceCore
attribute [local irreducible] ProductMarking.actual
variable (r : ℕ)
local notation "g₀" => 2*r+1
local notation "S" => strip (show 0<g₀ by omega) (VerticalAnnuli.second r) oddAngle
local notation "u" => Horizontal.upper g₀
local notation "l" => Horizontal.lower g₀
local notation "U" => (OddPeripheralMarks.exceptionalAccess r).map (Horizontal.upper g₀).continuous
local notation "L" => (OddPeripheralMarks.exceptionalAccess r).map (Horizontal.lower g₀).continuous

theorem second_fiber (t : unitInterval) : S (1,unitInterval.symm t)=OddAccess.down r t := by
  have h := congrArg (fun x : surface g₀ => (surfaceEquiv g₀ x).val.1) (odd_start r)
  let v := VerticalAnnuli.boundary g₀ (by omega) (VerticalAnnuli.second r,oddAngle 1)
  have a := congrArg Prod.fst ((actual g₀).apply_symm_apply (v.val,(1:unitInterval)))
  have b := congrArg Prod.fst ((actual g₀).apply_symm_apply ((OddAccess.q₂ r).val,(1:unitInterval)))
  have eqn : v.val=(OddAccess.q₂ r).val := a.symm.trans (h.trans b)
  apply Subtype.ext
  change ((actual g₀).symm (v.val,unitInterval.symm t)).val=_
  rw [eqn]; rfl

theorem second_bot : S (1,0)=l (OddAccess.q₂ r).val := by
  have h:=second_fiber r 1
  rw [unitInterval.symm_one,Path.target] at h
  exact h.trans (Subtype.ext rfl)

/-- The actual HNN route equals the exceptional access on the upper page,
the marked exceptional down-fiber, and the lower copy of that access reversed. -/
theorem second_route : OddMarkedRoute.route r=(U).trans ((OddAccess.down r).trans (L).symm) := by
  have ap (t : unitInterval) : OddMarkedRoute.approach r t=OddPeripheralMarks.exceptionalAccess r t :=
    congrArg (fun f : Path (south g₀) (OddAccess.q₂ r).val => f t) (OddMarkedRoute.approach_mark r)
  apply Path.ext
  funext t
  unfold OddMarkedRoute.route
  simp only [Path.trans_apply]
  split_ifs
  · exact congrArg u (ap _)
  · exact OddMarkedRoute.fiber_value r _
  · exact congrArg l (ap _)

end EmbeddedSurfaces.Geometry.Seed.VerticalWhisker
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalWhisker.route_class
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalWhisker.slope
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalWhisker.second_route
