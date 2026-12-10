import EmbeddedSurfaces.Geometry.Statements
import EmbeddedSurfaces.Algebra.LaurentAction
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Covering.Deck
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-! Research propositions for Niu v2, using the open complement model.
The final two declarations are propositions; this file does not prove them. -/

noncomputable section

open CategoryTheory Convexity
open scoped Simplicial Manifold ContDiff

namespace EmbeddedSurfaces.Geometry

abbrev chains (X : Type) [TopologicalSpace X] :=
  (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)

abbrev Simplex (n : ℕ) := StdSimplex ℝ (Fin (n + 1))

/-- The affine ordered n-simplex translated to put its barycentre at zero. Its
edge vectors from the zeroth vertex form the standard ordered basis. -/
def simplexCoordinates {n : ℕ} (s : Simplex n) : Fin n → ℝ :=
  fun i => s.weights i.succ - 1 / (n + 1 : ℝ)

/-- A singular simplex as a single generator of the integral singular chains. -/
def simplexChain {Y : Type} [TopologicalSpace Y] {n : ℕ} (s : C(Simplex n, Y)) :
    (chains Y).X n :=
  (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex (R := ModuleCat.of ℤ ℤ)
    ((TopCat.toSSetObjEquiv (TopCat.of Y) _).symm s) (1 : ℤ)

/-- The chosen global fundamental class agrees at the centre with the local
class of the ordered simplex in the chart. The equation takes place in integral
chains, modulo a boundary and a chain supported off the centre. -/
def PositiveChart {n : ℕ} {Y : Type} [TopologicalSpace Y] (o : Orientation n Y)
    (u : C(Fin n → ℝ, Y)) : Prop :=
  Topology.IsOpenEmbedding u ∧
  ∃ (s : C(Simplex n, Y)), (∀ z, s z = u (simplexCoordinates z)) ∧
    ∃ (z : (chains Y).cycles n)
      (a : (chains {y : Y // y ≠ u 0}).X n) (b : (chains Y).X (n + 1)),
      (chains Y).homologyπ n z = o 1 ∧
      (chains Y).iCycles n z = simplexChain s +
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
          (⟨Subtype.val, continuous_subtype_val⟩ : C({y : Y // y ≠ u 0}, Y))))
          (ModuleCat.of ℤ ℤ)).f n a + (chains Y).d (n + 1) n b

/-- Standard boundary orientation on the round sphere: use the hemisphere
chart whose zeroth coordinate is positive and whose subsequent coordinates,
divided by the zeroth, are the chart parameters. -/
def IsRoundOrientation {n : ℕ} (o : Orientation n (StandardSphere n)) : Prop :=
  ∃ u : C(Fin n → ℝ, StandardSphere n), PositiveChart o u ∧
    ∀ v, 0 < (u v).val 0 ∧ ∀ i : Fin n, (u v).val i.succ = (u v).val 0 * v i

abbrev OpenComplement {Y X : Type} (f : Y → X) := { x : X // x ∉ Set.range f }

/-- A commutative square of homeomorphisms of pairs restricts to their complements. -/
def complementHomeomorph {X Y S T : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace S] [TopologicalSpace T] {f : S → X} {g : T → Y}
    (A : X ≃ₜ Y) (b : S ≃ₜ T) (comm : ∀ s, A (f s) = g (b s)) :
    OpenComplement f ≃ₜ OpenComplement g :=
  A.subtype fun x => not_congr (by
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨b s, (comm s).symm⟩
    · rintro ⟨t, ht⟩
      refine ⟨b.symm t, A.injective ?_⟩
      simpa only [comm, b.apply_symm_apply] using ht)

/-- A homeomorphism induces the based fundamental-group isomorphism, with the
target basepoint exactly the image of the source basepoint. -/
def piOneCongr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : X ≃ₜ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (A x) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv A.toHomotopyEquiv).fullyFaithfulFunctor.mulEquivEnd
    (FundamentalGroupoid.mk x)

/-- Necessary condition for oriented topological equivalence, with no assumption
about basepoint preservation by an ambient homeomorphism. -/
theorem TopologicallyEquivalent.exists_complementGroupEquiv {X : ClosedOriented 4}
    {F G : SurfaceIn X} (heq : TopologicallyEquivalent F G) (x : OpenComplement F.parametrization) :
    ∃ y : OpenComplement G.parametrization,
      Nonempty (FundamentalGroup _ x ≃* FundamentalGroup _ y) := by
  obtain ⟨A, b, _, comm⟩ := heq
  let e := complementHomeomorph A.val b comm
  exact ⟨e x, ⟨piOneCongr e x⟩⟩

/-- A genuine counterclockwise transverse little circle in a positively
oriented local chart of the pair, with tangent coordinates placed first. -/
def IsPositiveMeridian {k : ℕ} {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    (f : Y → X) (oY : Orientation k Y) (oX : Orientation (k + 2) X)
    (m : C(unitInterval, OpenComplement f)) : Prop :=
  ∃ (u : C(Fin k → ℝ, Y)) (v : C(Fin (k + 2) → ℝ, X)),
    PositiveChart oY u ∧ PositiveChart oX v ∧
    (∀ a : Fin k → ℝ, v (Fin.append a (0 : Fin 2 → ℝ)) = f (u a)) ∧
    (∀ (a : Fin k → ℝ) (b : Fin 2 → ℝ), v (Fin.append a b) ∈ Set.range f ↔ b = (0 : Fin 2 → ℝ)) ∧
    ∀ t, (m t).val = v (Fin.append (0 : Fin k → ℝ)
      ![Real.cos (2 * Real.pi * (t : ℝ)), Real.sin (2 * Real.pi * (t : ℝ))])

/-- A connected regular infinite cyclic covering with specified positive
generator. The lifted meridian starts at a point and ends at its translate. -/
structure MeridianCover {k : ℕ} {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    (f : Y → X) (oY : Orientation k Y) (oX : Orientation (k + 2) X) where
  baseH1 : Nonempty (ℤ ≃ₗ[ℤ] Homology 1 (OpenComplement f))
  total : Type
  [topology : TopologicalSpace total]
  [connected : PathConnectedSpace total]
  projection : total → OpenComplement f
  covering : IsCoveringMap projection
  onto : Function.Surjective projection
  generator : deck projection
  fibers : ∀ x y, projection x = projection y → ∃! i : ℤ, (generator.val ^ i) x = y
  lift : C(unitInterval, total)
  positive : IsPositiveMeridian f oY oX ((⟨projection, covering.continuous⟩ :
    C(total, OpenComplement f)).comp lift)
  endpoint : lift 1 = generator.val (lift 0)

attribute [instance] MeridianCover.topology MeridianCover.connected

namespace MeridianCover

variable {k : ℕ} {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
  {f : Y → X} {oY : Orientation k Y} {oX : Orientation (k + 2) X}

/-- The action of the geometric positive deck generator on actual singular H₁. -/
def deckAction (P : MeridianCover f oY oX) :
    Homology 1 P.total ≃+ Homology 1 P.total :=
  ((integralHomology 1).mapIso (TopCat.isoOfHomeo P.generator.val)).toLinearEquiv.toAddEquiv

/-- The first integral singular homology of the covering space. -/
def AlexanderModule (P : MeridianCover f oY oX) := (Homology 1 P.total : Type)

instance (P : MeridianCover f oY oX) : AddCommGroup P.AlexanderModule :=
  inferInstanceAs (AddCommGroup (Homology 1 P.total))

instance (P : MeridianCover f oY oX) : Module (LaurentPolynomial ℤ) P.AlexanderModule :=
  LaurentAction.moduleOf P.deckAction

end MeridianCover

/-- A closed manifold package for an actual round sphere carrying o. -/
def roundSphere (n : ℕ) (hn : 0 < n) (o : Orientation n (StandardSphere n)) :
    ClosedOriented n where
  carrier := StandardSphere n
  connected := isConnected_iff_connectedSpace.mp (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 1)) _ (by norm_num : (0 : ℝ) ≤ 1))
  orientation := o

/-- The joint geometric conclusion in an ambient manifold X for a chosen knot. -/
def FamilyConclusion (g : ℕ) (X : ClosedOriented 4) (K : ClassicalKnot) : Prop :=
  ∃ (o₁ : Orientation 1 (StandardSphere 1)) (o₃ : Orientation 3 (StandardSphere 3)),
    IsRoundOrientation o₁ ∧ IsRoundOrientation o₃ ∧
    ∃ (Q : MeridianCover K.val o₁ o₃) (F : ℕ → SurfaceIn X),
      (∀ i j, i ≠ j → ¬ TopologicallyEquivalent (F i) (F j)) ∧
      ∀ i, HasGenus (F i).surface g ∧ topExtendable (F i) = ⊥ ∧ smoothExtendable (F i) = ⊥ ∧
        ∃ P : MeridianCover (F i).parametrization (F i).surface.orientation X.orientation,
          Nonempty (P.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] Q.AlexanderModule)

/-- Unproved geometric target for Theorem 1.1, with all clauses on the same family. -/
def Theorem_1_1 : Prop :=
  ∀ (g : ℕ), 3 ≤ g → ∀ (K : ClassicalKnot),
    ∃ o : Orientation 4 (StandardSphere 4),
      IsRoundOrientation o ∧ FamilyConclusion g (roundSphere 4 (by decide) o) K

/-- Unproved geometric target for Corollary 1.2. -/
def Corollary_1_2 : Prop :=
  ∀ X : ClosedOriented 4, SimplyConnectedSpace X.carrier →
    ∀ g : ℕ, 3 ≤ g → ∀ K : ClassicalKnot, FamilyConclusion g X K

end EmbeddedSurfaces.Geometry
