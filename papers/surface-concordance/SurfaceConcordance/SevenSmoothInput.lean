import SurfaceConcordance.SevenFaces
import SurfaceConcordance.BlockAll

/-! Two low-dimensional relative smoothing inputs. See SmoothingVII.md
for the reductions to surface smoothing and relative three-dimensional
change of smooth structure. Neither asserts existence of a thickening. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology Geometric GraphBuild GraphBuild.Separation Band Manifold
open GraphBuild.Cyclic
open scoped ContDiff Manifold
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold

namespace External

/-- Extend the prescribed product atlas on a smaller open annulus. -/
axiom atlas_on_annulus {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [PathConnectedSpace S] (o : ClosedOriented 2 S)
    (j : C(Cycle × Width,S)) (e : IsClosedEmbedding j) :
    ∃ ch : ChartedSpace (Euc 2) S, letI := ch
      IsManifold (𝓡 2) ∞ S ∧ Nonempty (OrientedAtlas 2 S) ∧
      IsSmoothEmbedding 𝓘(ℝ,ℝ) (𝓡 2) ∞ (fun u => j (u,zeroW)) ∧
      ∀ a σ : ℝ, σ = 1 ∨ σ = -1 → ∀ z : Plane, z.2 ∈ thin →
        RegularAt 2 (fun y : Plane => j (ang (y.1+a),clipW (σ*y.2))) z

/-- Relative change of smooth structure on an open chart region in a
three-manifold cut along a smooth hypersurface. The charts are given
by a local parametrization with affine isometric changes of coordinates.
There is no prescribed lower-dimensional subset to smooth. -/
axiom relative_chart_smoothing {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
    [CompactSpace S] [CompactSpace X] [T2Space S] [T2Space X]
    [SecondCountableTopology S] [SecondCountableTopology X]
    [PathConnectedSpace S] [PathConnectedSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 3) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 3) ∞ X]
    (f : C(S,X)) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (P : C(Plane × ℝ,X))
    (loc : ∀ x ∈ domain3, ∃ U ∈ 𝓝 x, InjOn P (U ∩ domain3))
    (change : ∀ x ∈ domain3, ∀ y ∈ domain3, P x = P y →
      ∃ a σ : ℝ, (σ = 1 ∨ σ = -1) ∧ step3 a σ x = y ∧
        ∀ z ∈ domain3, P (step3 a σ z) = P z)
    (meet : ∀ x ∈ domain3, P x ∈ range f ↔ x ∈ frontier slab)
    (trace : ∀ r : ℝ, r = -1 ∨ r = 1 → ∀ z : Plane, z.2 ∈ thin →
      ∃ g : Plane → S, RegularAt 2 g z ∧
        (fun y : Plane => P ((y.1,r),y.2)) =ᶠ[𝓝 z] f ∘ g)
    (K Z : Set X) (k : IsCompact K) (z : IsClosed Z) (dis : Disjoint K Z)
    (inChart : ∃ A : Set (Plane × ℝ), IsCompact A ∧ A ⊆ domain3 ∧ K ⊆ P '' A) :
    ∃ (h : X ≃ₜ X) (H : (ContinuousMap.id X).Homotopy (homeoMap h)),
      (∀ t, ∀ x ∈ range f ∪ Z, H (t,x) = x) ∧
      ∀ x ∈ domain3, P x ∈ K → NeatAt 3 id slab (h ∘ P) (range f) x

end External
end SurfaceConcordance
