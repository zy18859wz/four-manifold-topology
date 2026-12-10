import EmbeddedSurfaces.Geometry.RimTwoBridges

/-! On loops whose entire basing path and page avoid the open crossing
band, a single rim update is exactly the old structural inclusion. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
open Cutoff RoofStep RimIncidence
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
variable (D : ProductTube F.parametrization) (T : FramedTube s) (h : Aligned c s D)
variable {q : F.surface.carrier} (hq : q ∈ access c s)
local notation "A₀" => access c s
local notation "oldS" => D.unitSection (ContinuousMap.const _ 1)
local notation "N" => sectionMap c s D T h
local notation "O" => oldInNew c s D h
local notation "C" => oldOutside c s D h
local notation "D₁" => nextTube c s D T h
local notation "sw" => Path.Homotopic.Quotient.mk (switchPath c s D T h hq)
local notation "j" => oldFactor c s (C q)
local notation "incl" => into A₀

private theorem compose_on {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) {x : X} {u : Z} (p : Arrow u (g (f x))) (z : Loops X x) :
    mapBasedLoops g p (onLoops f x z) = mapBasedLoops (g.comp f) p z := by
  rw [←Based.based_refl,Based.compose]; simp

private theorem equal_at {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    (f g : C(P,Y)) (e : f=g) (x : P) (w : Loops P x) :
    mapBasedLoops g (.mk ((Path.refl (f x)).cast rfl (DFunLike.congr_fun e x).symm)) w =
      onLoops f x w := by
  subst g
  exact Based.based_refl _ _ _

private theorem access_loops (z : Loops A₀ ⟨q,hq⟩) :
    rebase (nextTrack c s D T h hq) (onLoops ((D₁).unitSection (ContinuousMap.const _ 1)) q (onLoops incl _ z)) =
      j (onLoops oldS q (onLoops incl _ z)) := by
  rw [next_basing]
  have eqn : (O).comp incl = (N).comp incl := ContinuousMap.ext fun x => (outside_section c s D T h x.property).symm
  have f := equal_at _ _ eqn ⟨q,hq⟩ z
  have old := old_push c s D h incl (.refl (C q)) z
  have es : j (onLoops ((oldS).comp incl) ⟨q,hq⟩ z) = onLoops ((O).comp incl) ⟨q,hq⟩ z := by
    refine (congrArg j (Based.based_refl ((oldS).comp incl) ⟨q,hq⟩ z).symm).trans ?_
    exact old.trans (Based.based_refl ((O).comp incl) ⟨q,hq⟩ z)
  exact (compose_on incl N sw z).trans (f.trans (es.symm.trans (congrArg j (onLoops_comp incl oldS ⟨q,hq⟩ z))))

/-- Tested on arbitrary page loops, with its supplied basing carried
entirely inside the actual accessible region. -/
theorem uncrossed {P : Type} [TopologicalSpace P] (f : C(P,F.surface.carrier)) (hf : ∀ x, f x ∈ A₀)
    {x : P} (p : Path q (f x)) (hp : ∀ t, p t ∈ A₀) (z : Loops P x) :
    rebase (nextTrack c s D T h hq)
      (onLoops ((D₁).unitSection (ContinuousMap.const _ 1)) q (mapBasedLoops f (.mk p) z)) =
        j (onLoops oldS q (mapBasedLoops f (.mk p) z)) := by
  let f₀ : C(P,A₀) := ⟨fun u => ⟨f u,hf u⟩,f.continuous.subtype_mk _⟩
  let p₀ : Path (⟨q,hq⟩ : A₀) (f₀ x) := {
    toFun := fun t => ⟨p t,hp t⟩
    continuous_toFun := p.continuous.subtype_mk _
    source' := Subtype.ext p.source
    target' := Subtype.ext p.target }
  have e : onLoops incl ⟨q,hq⟩ (mapBasedLoops f₀ (.mk p₀) z) = mapBasedLoops f (.mk p) z := by
    rw [← Based.based_refl,Based.compose,Path.Homotopic.Quotient.refl_trans]; rfl
  rw [← e]
  exact access_loops c s D T h hq _

end EmbeddedSurfaces.Geometry.Rim.NormalUpdate
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.uncrossed
