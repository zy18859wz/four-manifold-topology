import EmbeddedSurfaces.Geometry.RimVerticalConjugation
import EmbeddedSurfaces.Geometry.RimDiskRoofStep

/-! Passage from the actual old exterior to the actual new exterior through
the geometrically unchanged outside. The map is the old vertex of the
two-torus amalgam at the van Kampen basepoint. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
open RimIncidence Cutoff Amalgam RoofStep
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
local instance : PathConnectedSpace (c.outside k s.radius) := outsideConnected c s
local instance : PathConnectedSpace (SliceExterior k) := k.complement_pathConnected
local notation "outside" => c.outside k s.radius
local notation "newι" => into outside
local notation "oldι" => outsideIntoOld c s

private def toReference (x : outside) := PathConnectedSpace.somePath x (s.star c).center

def original (x : outside) : Loops outside x ≃* Loops (OpenComplement F.parametrization) (oldι x) :=
  let a := toReference c s x
  ((rebase a).symm.trans (outsideOldEquiv c s)).trans (rebase (a.map (oldι).continuous))

theorem original_apply (x : outside) (w : Loops outside x) : original c s x w = onLoops oldι x w := by
  let a := toReference c s x
  obtain ⟨n,rfl⟩ := (rebase a).surjective w
  change rebase (a.map (oldι).continuous) (outsideOldEquiv c s ((rebase a).symm (rebase a n))) = _
  rw [MulEquiv.symm_apply_apply,rebase_naturality]
  rfl

/-- Canonical old vertex inclusion, based at any common outside point.
When the edge maps are injective, this is the inclusion of the old group. -/
def oldFactor (x : outside) : Loops (OpenComplement F.parametrization) (oldι x) →* Loops (OpenComplement (c.replaceMap k)) x.val :=
  (onLoops newι x).comp (original c s x).symm.toMonoidHom

theorem oldFactor_on (x : outside) (w : Loops outside x) :
    oldFactor c s x (onLoops oldι x w) = onLoops newι x w := by
  rw [← original_apply]
  exact congrArg (onLoops newι x) ((original c s x).symm_apply_apply w)

/-- Identify this map as the old structural homomorphism in the geometric
van Kampen pushout, with no assumption on the two incidence maps. -/
theorem old_vertex (x : outside) (w : Loops (OpenComplement F.parametrization) (oldι x)) :
    let a := toReference c s x
    surgeryGroup c s ((rebase (a.map (newι).continuous)).symm (oldFactor c s x w)) =
      left (oldEdge c s) (RimSurgery.knotEdge (meridian s.normalCircle 1))
        ((rebase (a.map (oldι).continuous)).symm w) := by
  let a := toReference c s x
  obtain ⟨v,rfl⟩ := (original c s x).surjective w
  obtain ⟨n,rfl⟩ := (rebase a).surjective v
  dsimp only
  rw [original_apply,oldFactor_on,rebase_naturality,rebase_naturality,MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]
  have he := TwoOpen.presentation_fromU (s.star c) (oldEdge c s) (RimSurgery.knotEdge (meridian s.normalCircle 1))
    (outsideOldEquiv c s) (s.sideCoords c) (s.edgeCoords c) (old_incidence c s) (s.new_incidence c) n
  exact (congrArg (surgeryGroup c s) (Based.based_refl _ _ n).symm).trans he

private theorem include_based {P Y Z : Type*} [TopologicalSpace P] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(P,Y)) (j : C(Y,Z)) {p : P} {y : Y} (b : Arrow y (f p)) (w : Loops P p) :
    onLoops j y (mapBasedLoops f b w) = mapBasedLoops (j.comp f) (b.map j) w := by
  rw [← Based.based_refl,Based.compose]; simp

variable (D : ProductTube F.parametrization) (T : FramedTube s) (h : Aligned c s D)
local notation "C" => oldOutside c s D h
local notation "N" => sectionMap c s D T h
local notation "O" => oldInNew c s D h
local notation "oldS" => D.unitSection (ContinuousMap.const _ 1)

/-- Mapping an old based surface class by the old structural homomorphism
gives exactly the outside representative in the new complement, for every
source map and every choice of basing in the common outside. -/
theorem old_push {P : Type} [TopologicalSpace P] (f : C(P,F.surface.carrier)) {p : P}
    {x : outside} (b : Arrow x (C (f p))) (w : Loops P p) :
    oldFactor c s x (mapBasedLoops ((oldS).comp f) (b.map oldι) w) =
      mapBasedLoops ((O).comp f) (b.map newι) w := by
  let j := (C).comp f
  have ho := include_based j oldι b w
  have hn := include_based j newι b w
  change oldFactor c s x (mapBasedLoops ((oldι).comp j) (b.map oldι) w) =
    mapBasedLoops ((newι).comp j) (b.map newι) w
  rw [← ho,← hn,oldFactor_on]

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
variable (u : C(P,F.surface.carrier)) (v : C(Q,F.surface.carrier))
variable (hu : ∀ x, u x ∈ access c s) (hv : ∀ y, v y ∈ access c s)
variable (x : P) (y : Q) (θ : Circle)
variable (a : Path (u x) (entry c s θ)) (b : Path (exitPoint c s θ) (v y))
variable (ha : ∀ t, a t ∈ access c s) (hb : ∀ t, b t ∈ access c s)

include hv ha hb in
/-- Both page maps in a single equation with the actual old exterior
homomorphism. This is valid prior to any group-presentation choice. -/
theorem pages_old_group :
    let v₀ := Path.Homotopic.Quotient.mk (route c s θ a b)
    let sw := Path.Homotopic.Quotient.mk (switchPath c s D T h (hu x))
    let j := oldFactor c s (C (u x))
    let l := inserted c s D T h θ a
    (∀ z : Loops P x, mapBasedLoops ((N).comp u) sw z = j (onLoops ((oldS).comp u) x z)) ∧
    (∀ z : Loops Q y, mapBasedLoops ((N).comp v) (sw ▷ v₀.map N) z =
      l * (show Loops (OpenComplement (c.replaceMap k)) ((O) (u x)) from j (mapBasedLoops ((oldS).comp v) (v₀.map oldS) z)) * l⁻¹) := by
  dsimp only
  obtain ⟨pu,pv⟩ := pages c s D T h θ u v hu hv x y a b ha hb
  constructor
  · intro z
    have e : oldFactor c s (C (u x)) (mapBasedLoops ((oldS).comp u) (.refl _) z) = mapBasedLoops ((O).comp u) (.refl _) z := old_push c s D h u (.refl (C (u x))) z
    rw [Based.based_refl,Based.based_refl] at e
    exact (pu z).trans e.symm
  · intro z
    let f := Path.Homotopic.Quotient.mk (route c s θ a b)
    have e := old_push c s D h v (f.map C) z
    rw [← Path.Homotopic.Quotient.map_comp,← Path.Homotopic.Quotient.map_comp] at e
    change oldFactor c s _ (mapBasedLoops ((oldS).comp v) (f.map oldS) z) =
      mapBasedLoops ((O).comp v) (f.map O) z at e
    exact (pv z).trans (congrArg (fun w => inserted c s D T h θ a * w * (inserted c s D T h θ a)⁻¹) e.symm)

end EmbeddedSurfaces.Geometry.Rim.NormalUpdate
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.old_vertex
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.old_push

#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.pages_old_group
