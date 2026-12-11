import SurfaceConcordance.SevenExteriorGroup

/-! Classical inputs at the level of arbitrary spaces, bundles and pairs of closed sets. -/
noncomputable section
namespace SurfaceConcordance.Exterior
open Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

variable {X : Type u} [TopologicalSpace X]

def sharedLeft (A B : Set X) : C(↥(A ∩ B),A) :=
  ⟨fun x => ⟨x.val,x.property.1⟩,continuous_subtype_val.subtype_mk _⟩

def sharedRight (A B : Set X) : C(↥(A ∩ B),B) :=
  ⟨fun x => ⟨x.val,x.property.2⟩,continuous_subtype_val.subtype_mk _⟩

/-- A two-sided open collar of the common seam. -/
def Bicollar (A B : Set X) : Prop :=
  ∃ c : ↥(A ∩ B) × ℝ → X, IsOpenEmbedding c ∧
    (∀ x,c (x,0) = x.val) ∧
    (∀ x t,c (x,t) ∈ A ↔ t ≤ 0) ∧ ∀ x t,c (x,t) ∈ B ↔ 0 ≤ t

/-- Bundle charts for a given projection on an already topologized total space.
This is the usual definition of local triviality by fiber-preserving homeomorphisms. -/
def LocallyTrivial {S : Type*} [TopologicalSpace S] (π : C(X,S))
    (F : Type*) [TopologicalSpace F] : Prop :=
  ∀ s, ∃ U : Set S, s ∈ U ∧ IsOpen U ∧
    ∃ e : ↥(π ⁻¹' U) ≃ₜ ↥U × F, ∀ x,(e x).1.val = π x.val

abbrev Fiber {S : Type*} [TopologicalSpace S] (π : C(X,S)) (x : X) := π ⁻¹' {π x}
def inFiber {S : Type*} [TopologicalSpace S] (π : C(X,S)) (x : X) : Fiber π x := ⟨x,rfl⟩

end SurfaceConcordance.Exterior
namespace SurfaceConcordance.External
open Set Topology Exterior
universe u

/-- Hatcher, Algebraic Topology, Theorem 1.20. Enlarge both closed pieces
by the opposite open half collar. The two pieces and the common seam are
based deformation retracts of this open cover and its intersection. -/
axiom vanKampen_bicollar {X : Type u} [TopologicalSpace X] (A B : Set X)
    (clA : IsClosed A) (clB : IsClosed B) (cov : A ∪ B = univ) (seam : Bicollar A B)
    [PathConnectedSpace A] [PathConnectedSpace B] [PathConnectedSpace ↥(A ∩ B)]
    (z : ↥(A ∩ B)) :
    Amalgam (FundamentalGroup.map (sharedLeft A B) z)
      (FundamentalGroup.map (sharedRight A B) z)
      (FundamentalGroup.map (Sum.inclusion A) (sharedLeft A B z))
      (FundamentalGroup.map (Sum.inclusion B) (sharedRight A B z))

/-- Hatcher, Algebraic Topology, Proposition 4.48 and Theorem 4.41,
the low-degree sequence for a locally trivial bundle with connected base
and path-connected fiber. The total space is path-connected by lifting
base paths and joining their endpoints in the fibers. -/
axiom bundle_pi_one {X : Type u} {S F : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [TopologicalSpace F] [PathConnectedSpace S] [PathConnectedSpace F]
    (π : C(X,S)) (triv : LocallyTrivial π F) (x : X) :
    PathConnectedSpace X ∧ Function.Surjective (FundamentalGroup.map π x) ∧
      (FundamentalGroup.map π x).ker =
        (FundamentalGroup.map (Sum.inclusion (Fiber π x)) (inFiber π x)).range

end SurfaceConcordance.External

