import EmbeddedSurfaces.Geometry.RimIteratedMarking
import EmbeddedSurfaces.Geometry.RimAccessiblePage

/-! The two physical pages in the terminal marked pushout of two rim
surgeries. Their common basing crosses the first band and entirely avoids
the second one, so only the first longitude conjugates the lower page. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
open Cutoff RoofStep RimIncidence Amalgam Seed.BasedDiskGroup
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
variable (D : ProductTube F.parametrization) (T : FramedTube s) (h : Aligned c s D)
variable {P : Type} [TopologicalSpace P] (u v : C(P,F.surface.carrier)) (x : P)
variable (θ : Circle) (a : Path (u x) (entry c s θ)) (b : Path (exitPoint c s θ) (v x))
variable (hu : ∀ y, u y ∈ access c s) (hv : ∀ y, v y ∈ access c s)
variable (ha : ∀ t, a t ∈ access c s) (hb : ∀ t, b t ∈ access c s)
local notation "oldS" => D.unitSection (ContinuousMap.const _ 1)
local notation "N" => sectionMap c s D T h
local notation "sw" => Path.Homotopic.Quotient.mk (switchPath c s D T h (hu x))
local notation "D₁" => nextTube c s D T h
local notation "firstS" => (D₁).unitSection (ContinuousMap.const _ 1)
local notation "L" => oldEdge c s
local notation "R" => RimSurgery.knotEdge (meridian s.normalCircle 1)
local notation "lf" => right L R (toCenter s (T.constantLongitude 1),1)
local notation "ref" => oldMark c s D h θ a
local notation "e₁" => pushoutMark c s D h θ a
local notation "mark₁" => normalMark c s D T h θ a (hu x)
local notation "r₁" => Path.Homotopic.Quotient.mk (route c s θ a b)
local notation "oldρ" => (ref).symm.toMonoidHom.comp (onLoops oldS (u x))
local notation "ρ₁" => (mark₁).toMonoidHom.comp (onLoops firstS (u x))

private theorem map_on {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) {x : X} {u : Z} (p : Arrow u (g (f x))) (z : Loops X x) :
    mapBasedLoops g p (onLoops f x z) = mapBasedLoops (g.comp f) p z := by
  rw [←Based.based_refl,Based.compose]; simp

include hv ha hb in
theorem marked_pages (z : Loops P x) :
    ρ₁ (onLoops u x z) = left L R (oldρ (onLoops u x z)) ∧
      ρ₁ (mapBasedLoops v r₁ z) = MulAut.conj lf (left L R (oldρ (mapBasedLoops v r₁ z))) := by
  obtain ⟨onU,onV⟩ := pages_old_group c s D T h u v hu hv x x θ a b ha hb
  obtain ⟨old,knot⟩ := common_presentation c s D h θ a
  constructor
  · refine (congrArg e₁ ((next_basing c s D T h (hu x) _).trans ((map_on u N sw z).trans (onU z)))).trans ?_
    exact (old _).trans (congrArg (left L R) (congrArg (ref).symm (onLoops_comp u oldS x z)))
  · refine (congrArg e₁ ((next_basing c s D T h (hu x) _).trans ((Based.compose v N r₁ sw z).trans (onV z)))).trans ?_
    have el : e₁ (inserted c s D T h θ a)=lf := knot _
    rw [map_mul,map_mul,map_inv,el,MulAut.conj_apply]
    apply congrArg (fun t => lf*t*lf⁻¹)
    refine (old _).trans (congrArg (left L R) (congrArg (ref).symm ?_))
    have e := Based.compose v oldS r₁ (.refl ((oldS) (u x))) z
    rw [Path.Homotopic.Quotient.refl_trans] at e
    exact e.symm.trans (Based.based_refl oldS (u x) _)

variable (c₂ : Coordinates (c.replacement k)) {k₂ : LongArc} (s₂ : Cutoff k₂)
variable (T₂ : FramedTube s₂) (h₂ : Aligned c₂ s₂ (nextTube c s D T h))
variable (φ : Circle) (a₂ : Path (u x) (entry (F:=c.replacement k) c₂ s₂ φ))
variable (hu₂ : ∀ y, u y ∈ access (F:=c.replacement k) c₂ s₂) (hv₂ : ∀ y, v y ∈ access (F:=c.replacement k) c₂ s₂)
variable (miss : ∀ t, (route c s θ a b) t ∈ access (F:=c.replacement k) c₂ s₂)
local notation "V₁" => secondVertex c s D T h θ a (hu x) c₂ s₂ h₂ φ a₂
local notation "D₂" => nextTube c₂ s₂ D₁ T₂ h₂
local notation "secondS" => (D₂).unitSection (ContinuousMap.const _ 1)
local notation "e₂" => pushoutMark c₂ s₂ D₁ h₂ φ a₂
local notation "mark₂" => normalMark c₂ s₂ D₁ T₂ h₂ φ a₂ (hu₂ x)
local notation "L₂" => oldEdge c₂ s₂
local notation "R₂" => RimSurgery.knotEdge (meridian s₂.normalCircle 1)
local notation "old" => (left L₂ R₂).comp (V₁).symm.toMonoidHom
local notation "ρ₂" => (mark₂).toMonoidHom.comp (onLoops secondS (u x))

private theorem transfer (w : Loops _ ((firstS) (u x))) :
    e₂ (oldFactor c₂ s₂ (oldOutside c₂ s₂ D₁ h₂ (u x)) w) = old (mark₁ w) := by
  refine ((common_presentation c₂ s₂ D₁ h₂ φ a₂).1 _).trans (congrArg (left L₂ R₂) ?_)
  apply (V₁).injective
  change V₁ ((oldMark c₂ s₂ D₁ h₂ φ a₂).symm w) = V₁ ((V₁).symm (mark₁ w))
  rw [MulEquiv.apply_symm_apply]
  change mark₁ ((oldMark c₂ s₂ D₁ h₂ φ a₂) ((oldMark c₂ s₂ D₁ h₂ φ a₂).symm w)) = _
  rw [MulEquiv.apply_symm_apply]

include hv ha hb hv₂ miss in
theorem terminal_pages (z : Loops P x) :
    ρ₂ (onLoops u x z) = old (left L R (oldρ (onLoops u x z))) ∧
      ρ₂ (mapBasedLoops v r₁ z) = MulAut.conj (old lf) (old (left L R (oldρ (mapBasedLoops v r₁ z)))) := by
  obtain ⟨p,q⟩ := marked_pages c s D T h u v x θ a b hu hv ha hb z
  have e := transfer c s D T h u x θ a hu c₂ s₂ h₂ φ a₂
  constructor
  · have eqn := uncrossed c₂ s₂ D₁ T₂ h₂ (hu₂ x) u hu₂ (Path.refl (u x)) (fun _ => hu₂ x) z
    change rebase (nextTrack c₂ s₂ D₁ T₂ h₂ (hu₂ x)) (onLoops secondS _ (mapBasedLoops u (.refl _) z)) = _ at eqn
    rw [Based.based_refl] at eqn
    have ep := (congrArg e₂ eqn).trans (e _)
    change _=old (mark₁ (onLoops firstS (u x) (mapBasedLoops u (.refl (u x)) z))) at ep
    rw [Based.based_refl] at ep
    exact ep.trans (congrArg old p)
  · have eqn := uncrossed c₂ s₂ D₁ T₂ h₂ (hu₂ x) v hv₂ (route c s θ a b) miss z
    refine (congrArg e₂ eqn).trans ((e _).trans ((congrArg old q).trans ?_))
    rw [MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]

end EmbeddedSurfaces.Geometry.Rim.NormalUpdate
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.marked_pages
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.terminal_pages
