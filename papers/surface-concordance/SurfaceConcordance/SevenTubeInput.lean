import SurfaceConcordance.SevenTubeProfile
import SurfaceConcordance.MoveTubeInput

/-! Standard relative general position for arcs, and an interval framing
in prescribed endpoint slice coordinates. Neither produces a surgery. -/
noncomputable section
namespace SurfaceConcordance.Handle
open Set Topology Manifold Filter Geometric
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Band
variable {S R W : Type*} [TopologicalSpace S] [TopologicalSpace R] [TopologicalSpace W]
  [ChartedSpace V S] [ChartedSpace V R] [ChartedSpace (Euc 4) W]
  (f : C(S,W)) (g : C(R,W)) (s : S) (r : R) (U : Set W)

/-- The line tangent to the arc is independent of the tangent plane at
the endpoint. The manifolds have positive codimension, so this is weaker
than spanning the ambient tangent space. -/
def Independent (γ : ℝ → W) (t : ℝ) : Prop :=
  ∀ (v : TangentSpace 𝓘(ℝ,ℝ) t) (u : TangentSpace (𝓡 2) s),
    (show Euc 4 from mfderiv 𝓘(ℝ,ℝ) (𝓡 4) γ t v) = mfderiv (𝓡 2) (𝓡 4) f s u → v = 0

structure Arc where
  γ : ℝ → W
  inj : InjOn γ (Icc 0 1)
  smooth : ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ γ
  regular : ∀ t ∈ Icc (0:ℝ) 1,Function.Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) γ t)
  start : γ 0 = f s
  finish : γ 1 = g r
  first : Independent f s γ 0
  last : Independent g r γ 1
  stays : MapsTo γ (Icc 0 1) U
  avoids : MapsTo γ (Ioo 0 1) (range f ∪ range g)ᶜ

/-- An ordinary four-dimensional coordinate neighbourhood along the arc.
The two source charts are specified before taking the neighbourhood.
The spare transverse line permits either endpoint orientation. -/
structure Strip (j : V → S) (k : V → R) where
  a : ℝ
  b : ℝ
  pos : 0 < a
  pos' : 0 < b
  P : Box → W
  reg : ∀ z ∈ block,RegularAt 4 P z
  inj : InjOn P block
  inside : MapsTo P block U
  bottom : ∀ x : V,‖x‖ ≤ 3 → P (x,0,0) = f (j (a • x))
  top : ∀ x : V,‖x‖ ≤ 3 → P (x,1,0) = g (k (b • x))
  hits_bot : ∀ z ∈ block,P z ∈ range f → z.2.1 = 0 ∧ z.2.2 = 0
  hits_top : ∀ z ∈ block,P z ∈ range g → z.2.1 = 1 ∧ z.2.2 = 0

end SurfaceConcordance.Handle
namespace SurfaceConcordance.External
open Geometric Set Handle Manifold Band
open scoped Manifold ContDiff

/-- Relative general position for arcs, dimensions 1, 2 and 4. -/
axiom joining_arc {S R W : Type*}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace R] [T2Space R] [SecondCountableTopology R] [CompactSpace R]
  [ChartedSpace (Euc 2) R] [IsManifold (𝓡 2) ∞ R]
  [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
  [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]
    (f : C(S,W)) (g : C(R,W)) (hf : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (hg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g) (dis : Disjoint (range f) (range g))
    (U : Set W) (op : IsOpen U) (pc : IsPathConnected U)
    (s : S) (r : R) (hs : f s ∈ U) (hr : g r ∈ U) : Nonempty (Arc f g s r U)

/-- Relative tubular coordinates on a compact interval, with prescribed
parametrizations of submanifold germs in its terminal slices. -/
axiom interval_coordinates {S R W : Type*}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace R] [T2Space R] [SecondCountableTopology R] [CompactSpace R]
  [ChartedSpace (Euc 2) R] [IsManifold (𝓡 2) ∞ R]
  [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
  [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]
    (f : C(S,W)) (g : C(R,W)) (hf : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (hg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g) (dis : Disjoint (range f) (range g))
    (U : Set W) (op : IsOpen U) (j : V → S) (k : V → R)
    (ej : Patch.Etale (n:=2) j) (ek : Patch.Etale (n:=2) k)
    (γ : Arc f g (j 0) (k 0) U) :
    ∃ P : Strip f g U j k,∀ t ∈ Icc (0 : ℝ) 1,P.P (0,t,0) = γ.γ t

end SurfaceConcordance.External
