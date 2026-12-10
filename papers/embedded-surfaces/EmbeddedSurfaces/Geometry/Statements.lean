import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Geometric objects and extendable mapping classes of oriented embedded surfaces. -/

noncomputable section

open CategoryTheory Manifold
open scoped Manifold ContDiff

namespace EmbeddedSurfaces.Geometry

abbrev Euclid (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev StandardSphere (n : ℕ) := Metric.sphere (0 : Euclid (n + 1)) 1

abbrev integralHomology (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)

abbrev Homology (n : ℕ) (X : Type) [TopologicalSpace X] :=
  (integralHomology n).obj (TopCat.of X)

/-- An integral fundamental class, expressed by the isomorphism taking 1 to it.
Used on compact, connected boundaryless manifolds of dimension n. -/
abbrev Orientation (n : ℕ) (X : Type) [TopologicalSpace X] :=
  ℤ ≃ₗ[ℤ] Homology n X

/-- Hausdorff, second-countable, compact, connected smooth manifold without boundary,
equipped with a generator of its top-dimensional integral singular homology. -/
structure ClosedOriented (n : ℕ) where
  carrier : Type
  [topology : TopologicalSpace carrier]
  [charts : ChartedSpace (Euclid n) carrier]
  [smooth : IsManifold (𝓡 n) ∞ carrier]
  [hausdorff : T2Space carrier]
  [countableBasis : SecondCountableTopology carrier]
  [compact : CompactSpace carrier]
  [connected : ConnectedSpace carrier]
  orientation : Orientation n carrier

attribute [instance] ClosedOriented.topology ClosedOriented.charts ClosedOriented.smooth
  ClosedOriented.hausdorff ClosedOriented.countableBasis ClosedOriented.compact
  ClosedOriented.connected

/-- Genus by the first Betti number for closed connected oriented surfaces. -/
def HasGenus (S : ClosedOriented 2) (g : ℕ) : Prop :=
  Nonempty (Homology 1 S.carrier ≃ₗ[ℤ] (Fin (2 * g) → ℤ))

/-- A parametrized smooth embedded surface. The orientation on its image is the
one induced from its domain. -/
structure SurfaceIn (X : ClosedOriented 4) where
  surface : ClosedOriented 2
  parametrization : surface.carrier → X.carrier
  embedded : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ parametrization

/-- A smooth parametrized classical knot in the standard 3-sphere. -/
abbrev ClassicalKnot :=
  { k : StandardSphere 1 → StandardSphere 3 // IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ k }

/-- Preservation of the two fundamental classes by the induced map on integral homology. -/
def Preserves {n : ℕ} {X Y : ClosedOriented n} (f : X.carrier ≃ₜ Y.carrier) : Prop :=
  (integralHomology n).map (TopCat.ofHom (f : C(X.carrier, Y.carrier))) (X.orientation 1) =
    Y.orientation 1

theorem preserves_id {n : ℕ} (X : ClosedOriented n) :
    Preserves (X := X) (Y := X) 1 := by
  change (integralHomology n).map (𝟙 (TopCat.of X.carrier)) _ = _
  rw [(integralHomology n).map_id]
  rfl

theorem Preserves.trans {n : ℕ} {X Y Z : ClosedOriented n}
    {f : X.carrier ≃ₜ Y.carrier} {g : Y.carrier ≃ₜ Z.carrier}
    (hf : Preserves (X := X) (Y := Y) f) (hg : Preserves (X := Y) (Y := Z) g) :
    Preserves (X := X) (Y := Z) (f.trans g) := by
  change (integralHomology n).map
    (TopCat.ofHom (f : C(X.carrier,Y.carrier)) ≫ TopCat.ofHom (g : C(Y.carrier,Z.carrier))) _ = _
  rw [(integralHomology n).map_comp, ModuleCat.comp_apply]
  unfold Preserves at hf hg
  rw [hf, hg]

theorem Preserves.symm {n : ℕ} {X Y : ClosedOriented n} {f : X.carrier ≃ₜ Y.carrier}
    (hf : Preserves (X := X) (Y := Y) f) : Preserves (X := Y) (Y := X) f.symm := by
  unfold Preserves at *
  rw [← hf]
  exact ModuleCat.inv_hom_apply ((integralHomology n).mapIso (TopCat.isoOfHomeo
    (X := TopCat.of X.carrier) (Y := TopCat.of Y.carrier) f)) (X.orientation 1)

/-- The group of homeomorphisms preserving the fundamental class. -/
def positive {n : ℕ} (X : ClosedOriented n) : Subgroup (X.carrier ≃ₜ X.carrier) where
  carrier := {f | Preserves (X := X) (Y := X) f}
  one_mem' := preserves_id X
  mul_mem' {_ _} hf hg := hg.trans hf
  inv_mem' {_} hf := hf.symm

/-- Equality of oriented images up to an orientation-preserving ambient homeomorphism. -/
def TopologicallyEquivalent {X : ClosedOriented 4} (F G : SurfaceIn X) : Prop :=
  ∃ (A : positive X) (b : F.surface.carrier ≃ₜ G.surface.carrier),
    Preserves (X := F.surface) (Y := G.surface) b ∧
    ∀ x, A.val (F.parametrization x) = G.parametrization (b x)

/-- A jointly continuous family of homeomorphisms in H, including joint continuity of inverses. -/
structure Family {Y : Type} [TopologicalSpace Y] (H : Subgroup (Y ≃ₜ Y)) where
  atTime : unitInterval → H
  forward : Continuous (fun p : unitInterval × Y => (atTime p.1).val p.2)
  backward : Continuous (fun p : unitInterval × Y => (atTime p.1).val.symm p.2)

namespace Family

variable {Y : Type} [TopologicalSpace Y] {H : Subgroup (Y ≃ₜ Y)}

def constant (f : H) : Family H where
  atTime _ := f
  forward := f.val.continuous.comp continuous_snd
  backward := f.val.symm.continuous.comp continuous_snd

def mul (a b : Family H) : Family H where
  atTime t := a.atTime t * b.atTime t
  forward := a.forward.comp (continuous_fst.prodMk b.forward)
  backward := b.backward.comp (continuous_fst.prodMk a.backward)

def inv (a : Family H) : Family H where
  atTime t := (a.atTime t)⁻¹
  forward := a.backward
  backward := a.forward

end Family

/-- Endpoints of isotopies starting at the identity, through elements of H. -/
def isotopicToOne {Y : Type} [TopologicalSpace Y] (H : Subgroup (Y ≃ₜ Y)) :
    Subgroup H where
  carrier := {f | ∃ a : Family H, a.atTime 0 = 1 ∧ a.atTime 1 = f}
  one_mem' := ⟨Family.constant 1, rfl, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a.mul b, by simp [Family.mul, ha, hb], rfl⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a.inv, by simp [Family.inv, ha], rfl⟩

instance {Y : Type} [TopologicalSpace Y] (H : Subgroup (Y ≃ₜ Y)) :
    (isotopicToOne H).Normal where
  conj_mem := by
    rintro _ ⟨a, ha, rfl⟩ g
    exact ⟨((Family.constant g).mul a).mul (Family.constant g⁻¹),
      by simp [Family.mul, Family.constant, ha], rfl⟩

/-- Orientation-preserving surface mapping classes in the homeomorphism model. -/
abbrev MappingClass (S : ClosedOriented 2) := (positive S) ⧸ isotopicToOne (positive S)

/-- Smooth positive self-homeomorphisms. Both directions must be smooth. -/
def smoothPositive {n : ℕ} (X : ClosedOriented n) : Subgroup (positive X) where
  carrier := {f | ContMDiff (𝓡 n) (𝓡 n) ∞ f.val ∧ ContMDiff (𝓡 n) (𝓡 n) ∞ f.val.symm}
  one_mem' := ⟨contMDiff_id, contMDiff_id⟩
  mul_mem' := by
    intro f g hf hg
    exact ⟨hf.1.comp hg.1, hg.2.comp hf.2⟩
  inv_mem' := by
    intro f hf
    exact ⟨hf.2, hf.1⟩

/-- Ambient and surface symmetries agreeing pointwise via the parametrization. -/
def compatible {X : ClosedOriented 4} (F : SurfaceIn X) :
    Subgroup (positive X × positive F.surface) where
  carrier := {p | ∀ x, p.1.val (F.parametrization x) = F.parametrization (p.2.val x)}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb x
    exact (congrArg a.1.val (hb x)).trans (ha (b.2.val x))
  inv_mem' := by
    intro a ha x
    apply a.1.val.injective
    simpa using (ha (a.2.val.symm x)).symm

/-- Pass from a pair of representatives to the mapping class of its surface component. -/
def surfaceClass {X : ClosedOriented 4} (F : SurfaceIn X) :
    (positive X × positive F.surface) →* MappingClass F.surface :=
  (QuotientGroup.mk' _).comp (MonoidHom.snd _ _)

/-- Image of topologically compatible pairs in the surface mapping class group. -/
def topExtendable {X : ClosedOriented 4} (F : SurfaceIn X) : Subgroup (MappingClass F.surface) :=
  (compatible F).map (surfaceClass F)

/-- Image of smooth compatible pairs in the same surface mapping class group. -/
def smoothExtendable {X : ClosedOriented 4} (F : SurfaceIn X) : Subgroup (MappingClass F.surface) :=
  (compatible F ⊓ (smoothPositive X).prod (smoothPositive F.surface)).map (surfaceClass F)

/-- A direct criterion for triviality: the surface restriction of every compatible
pair admits an isotopy to the identity through positive homeomorphisms. -/
theorem topExtendable_eq_bot_iff {X : ClosedOriented 4} (F : SurfaceIn X) :
    topExtendable F = ⊥ ↔ ∀ p ∈ compatible F, p.2 ∈ isotopicToOne (positive F.surface) := by
  constructor
  · intro h p hp
    have hm : surfaceClass F p ∈ topExtendable F := ⟨p, hp, rfl⟩
    rw [h, Subgroup.mem_bot] at hm
    exact (QuotientGroup.eq_one_iff p.2).mp hm
  · intro h
    apply le_bot_iff.mp
    rintro _ ⟨p, hp, rfl⟩
    exact (QuotientGroup.eq_one_iff p.2).mpr (h p hp)

theorem smoothExtendable_le_topExtendable {X : ClosedOriented 4} (F : SurfaceIn X) :
    smoothExtendable F ≤ topExtendable F := Subgroup.map_mono inf_le_left

theorem smoothExtendable_eq_bot {X : ClosedOriented 4} (F : SurfaceIn X)
    (h : topExtendable F = ⊥) : smoothExtendable F = ⊥ :=
  le_bot_iff.mp (h ▸ smoothExtendable_le_topExtendable F)

end EmbeddedSurfaces.Geometry
