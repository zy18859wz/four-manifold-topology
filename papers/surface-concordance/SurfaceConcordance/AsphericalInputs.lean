import SurfaceConcordance.AsphericalTrace
import SurfaceConcordance.GenericTracks
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.Homotopy.Contractible

/-! Three independent classical inputs used for Proposition 2.13.
The comparison with their original formulations is in docs/Aspherical.md. -/
noncomputable section
namespace SurfaceConcordance
open scoped Manifold ContDiff
open Geometric
universe u

/-- The universal covering space is contractible. A contractible connected
cover is automatically simply connected, hence universal. -/
def HasContractibleCover (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (q : C(Y,X)),
    IsCoveringMap (q : Y → X) ∧ Function.Surjective q ∧ ContractibleSpace Y

/-- Under the explicit closed connected surface hypotheses below this characterizes
orientable genus g. It selects no particular orientation. -/
def HasSurfaceGenus {S : Type*} [TopologicalSpace S] (s : S) (g : ℕ) : Prop :=
  Nonempty (Group.Abelianization (FundamentalGroup S s) ≃* Multiplicative (Fin (2*g) → ℤ))

/-- Category B, classical. Gottlieb, Covering transformations and universal
fibrations (1969), Lemma 2, injectivity part, on smooth manifolds of CW type. -/
axiom External.gottlieb_evaluation_injective (m n : ℕ)
    (P K : Type*) [TopologicalSpace P] [TopologicalSpace K]
    [ChartedSpace (Euc m) P] [ChartedSpace (Euc n) K]
    [IsManifold (𝓡 m) ∞ P] [IsManifold (𝓡 n) ∞ K]
    [T2Space P] [T2Space K] [SecondCountableTopology P] [SecondCountableTopology K]
    [CompactSpace P] [ConnectedSpace P] [ConnectedSpace K]
    (asph : HasContractibleCover K) (v : P) (f : C(P,K)) :
    Function.Injective (FundamentalGroup.map (evaluateAt v K) f)

/-- Category B, classical. Classification of closed connected surfaces, the
case of free abelianization of rank two. -/
axiom External.closed_surface_torus (S : Type*) [TopologicalSpace S]
    [ChartedSpace (Euc 2) S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] (s : S) (genus : HasSurfaceGenus s 1) :
    Nonempty (S ≃ₜ TwoTorus)

/-- Category B, classical. The fundamental group of a closed orientable surface
of genus at least two has trivial center. -/
axiom External.closed_surface_centerless (S : Type*) [TopologicalSpace S]
    [ChartedSpace (Euc 2) S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] (s : S) (g : ℕ) (hg : 2 ≤ g)
    (genus : HasSurfaceGenus s g) : Subgroup.center (FundamentalGroup S s) = ⊥

end SurfaceConcordance
