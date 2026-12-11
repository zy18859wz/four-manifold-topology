import SurfaceConcordance.PreferredSurjectivity

/-! Phase II. A pointed covering corresponding to the actual image of the whiskered
induced homomorphism. The sole external input in this module is Hatcher, Algebraic
Topology, Proposition 1.36 (existence part of covering-space classification). -/
noncomputable section
namespace SurfaceConcordance
open CategoryTheory
universe u

/-- The inclusion of a sufficiently small open neighbourhood kills every based loop. -/
def SemilocallySimplyConnected (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ ∃ hx : x ∈ U,
    ∀ g : FundamentalGroup U ⟨x,hx⟩, FundamentalGroup.map
      (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X)) ⟨x,hx⟩ g = 1

/-- An ordinary pointed connected covering. The equality is in the fundamental group
of the *specified* basepoint. No existence of embeddings or of lifts is a field. -/
structure SubgroupCover {X : Type u} [TopologicalSpace X] (x : X) (H : Subgroup (FundamentalGroup X x)) where
  Total : Type u
  [topology : TopologicalSpace Total]
  [pathConnected : PathConnectedSpace Total]
  projection : C(Total,X)
  covering : IsCoveringMap (projection : Total → X)
  point : Total
  over : projection point = x
  image_eq : (FundamentalGroup.mapOfEq projection over).range = H

attribute [instance] SubgroupCover.topology SubgroupCover.pathConnected

/-- Category B, classical. Hatcher, Algebraic Topology, Prop. 1.36, p. 67.
The construction uses path classes from x and has a path-connected total space. -/
axiom External.hatcher_subgroup_cover {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] (hs : SemilocallySimplyConnected X)
    (x : X) (H : Subgroup (FundamentalGroup X x)) : Nonempty (SubgroupCover x H)

variable {S : Type*} {X : Type u} [TopologicalSpace S] [TopologicalSpace X]
  (f : C(S,X)) (v : S) {x : X} (basePath : Path x (f v))

/-- Travel from x to f(v), traverse the image of a loop, and undo the access path. -/
def surfaceHom : FundamentalGroup S v →* FundamentalGroup X x where
  toFun g := .of (FundamentalGroupoid.fromPath ⟦basePath⟧ ≫ (FundamentalGroup.map f v g).asHom ≫
    inv (FundamentalGroupoid.fromPath ⟦basePath⟧))
  map_one' := by apply End.ext; simp
  map_mul' g h := by apply End.ext; simp [Category.assoc]

def surfaceImage := (surfaceHom f v basePath).range

def chosenCover [PathConnectedSpace X] [LocallyPathConnectedSpace X] (hs : SemilocallySimplyConnected X) :
    SubgroupCover x (surfaceImage f v basePath) := (External.hatcher_subgroup_cover hs x _).some

namespace SubgroupCover
variable (C : SubgroupCover x (surfaceImage f v basePath))
def access : Path (C.projection C.point) (f v) := basePath.cast C.over rfl

theorem image_at_mark :
    HasWhiskeredImage C.projection C.point f v (access f v basePath C) := by
  rcases C with @⟨E, top, pc, p, hp, w, hw, im⟩
  subst x
  change Set.range (basedImageLoop p w f v _) = _
  have eq : (FundamentalGroup.mapOfEq p (rfl : p w = p w)) = FundamentalGroup.map p w := by
    ext a
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  rw [eq] at im
  exact congrArg SetLike.coe im.symm

variable [PathConnectedSpace S] [LocallyPathConnectedSpace S]
/-- Existence, with no injectivity restriction, of the actual preferred initial lift. -/
theorem preferred_exists :
    ∃! F : C(S,C.Total), F v = (preferredPoint C.projection C.covering C.point f v
      (access f v basePath C)).val ∧ (C.projection : C.Total → X) ∘ F = f ∧
      Function.Surjective (FundamentalGroup.map F v) :=
  existsUnique_preferredLift_surjective _ _ _ _ _ _ (image_at_mark f v basePath C)

def preferred : C(S,C.Total) := (preferred_exists f v basePath C).exists.choose

theorem preferred_spec :
    (preferred f v basePath C) v = (preferredPoint C.projection C.covering C.point f v
      (access f v basePath C)).val ∧ (C.projection : C.Total → X) ∘ preferred f v basePath C = f ∧
      Function.Surjective (FundamentalGroup.map (preferred f v basePath C) v) :=
  (preferred_exists f v basePath C).exists.choose_spec
end SubgroupCover
end SurfaceConcordance
