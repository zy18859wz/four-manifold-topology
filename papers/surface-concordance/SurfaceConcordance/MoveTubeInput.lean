import SurfaceConcordance.MoveCount
import SurfaceConcordance.ProductStatement

/-! Two classical manifold facts. Source checks and passage to coordinates
are recorded in docs/Move.md. -/
noncomputable section
namespace SurfaceConcordance
open Geometric Filter Topology Set
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace Band
variable {E D M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace D] [TopologicalSpace M] {n : ℕ} [ChartedSpace (Euc n) M]

/-- Smoothness and a smooth inverse germ in real local coordinates. -/
structure RegularAt (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (g : E → M) (x : E) : Prop where
  smooth : ContMDiffAt 𝓘(ℝ,E) (𝓡 n) ∞ g x
  inverse : ∃ q : M → E, ContMDiffAt (𝓡 n) 𝓘(ℝ,E) ∞ q (g x) ∧ q (g x) = x ∧
    g ∘ q =ᶠ[𝓝 (g x)] id ∧ q ∘ g =ᶠ[𝓝 x] id

/-- A neat immersion of a compact domain in translation coordinates.
The extension is required only as a germ at each source point. At the seam
the transverse defining function cuts out the domain on its negative side. -/
def NeatAt (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (π : E → D) (K : Set D) (b : D → M) (T : Set M) (x : E) : Prop :=
  ∃ g : E → M, g =ᶠ[𝓝[π ⁻¹' K] x] b ∘ π ∧
    (∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) (𝓡 n) ∞ g y) ∧ Function.Injective (mfderiv 𝓘(ℝ,E) (𝓡 n) g x) ∧
    (π x ∈ frontier K → ∃ a : M → ℝ,
      (∀ᶠ m in 𝓝 (g x), ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) ∞ a m) ∧
      (∀ᶠ m in 𝓝 (g x), m ∈ T ↔ a m = 0) ∧
      (∀ᶠ y in 𝓝 x, π y ∈ K ↔ a (g y) ≤ 0) ∧
      fderiv ℝ (a ∘ g) x ≠ 0)

end Band

open Band
/-- Relative tubular neighbourhood theorem for a compact neat hypersurface,
written using the oriented normal line on a double parametrization.
The cover charts have translations as transition maps. The involution
in the parametrization reverses orientation. The target dimension is
arbitrary. No isotopy or geometry of moving maps is included here. -/
axiom External.neat_normal {n : ℕ} {E D M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace D] [T2Space D] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (Euc (n+1)) M] [IsManifold (𝓡 (n+1)) ∞ M]
    (o : OrientedAtlas (n+1) M) (dim : Module.finrank ℝ E = n)
    (π : E → D) (pc : Continuous π) (po : IsOpenMap π) (ps : Function.Surjective π)
    (pl : ∀ x, ∃ V ∈ 𝓝 x, InjOn π V)
    (pt : ∀ x y, π x = π y → ∀ z, π (z + (y-x)) = π z)
    (δ : D → D) (dc : Continuous δ) (dd : Function.Involutive δ) (free : ∀ x, δ x ≠ x)
    (L : E →ₗ[ℝ] E) (a : E) (rev : LinearMap.det L < 0)
    (acts : ∀ x, π (L x+a) = δ (π x))
    (K : Set D) (ck : IsCompact K) (inv : ∀ x ∈ K, δ x ∈ K)
    (b : D → M) (bc : ContinuousOn b K)
    (fib : ∀ x ∈ K, ∀ y ∈ K, b x = b y ↔ y = x ∨ y = δ x)
    (T : Set M) (cl : IsClosed T) (seam : ∀ x ∈ K, b x ∈ T ↔ x ∈ frontier K)
    (imm : ∀ x, π x ∈ K → NeatAt (n+1) π K b T x)
    (O : Set M) (op : IsOpen O) (contains : MapsTo b K O) :
    ∃ (U : Set D) (N : D × ℝ → M), IsOpen U ∧ K ⊆ U ∧
      (∀ x ∈ K, N (x,0) = b x) ∧
      (∀ x ∈ U, ∀ s, N (x,s) ∈ O ∧ (N (x,s) ∈ T ↔ x ∈ frontier K)) ∧
      (∀ x ∈ U, ∀ y ∈ U, ∀ s t, N (x,s) = N (y,t) ↔
        (y = x ∧ t = s) ∨ (y = δ x ∧ t = -s)) ∧
      ∀ x, π x ∈ U → ∀ s, RegularAt (n+1) (fun z : E × ℝ => N (π z.1,z.2)) (x,s)

/-- The embedding corestriction theorem and the inverse function theorem
in equal dimensions, in chart coordinates. -/
axiom External.immersion_corestriction {n m : ℕ} {E S X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace S] [TopologicalSpace X] [T2Space S] [T2Space X]
    [ChartedSpace (Euc n) S] [ChartedSpace (Euc m) X]
    [IsManifold (𝓡 n) ∞ S] [IsManifold (𝓡 m) ∞ X]
    (dim : Module.finrank ℝ E = n) (f : S → X)
    (ef : Manifold.IsSmoothEmbedding (𝓡 n) (𝓡 m) ∞ f) (g : E → S)
    (sm : ContMDiff 𝓘(ℝ,E) (𝓡 m) ∞ (f ∘ g))
    (rank : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E) (𝓡 m) (f ∘ g) x)) :
    Patch.Etale (n:=n) g

end SurfaceConcordance

