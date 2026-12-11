import SurfaceConcordance.BlockGraph
import SurfaceConcordance.BandSixHomotopy
import SurfaceConcordance.Heil

/-! Smooth a single bicollared surface in a prescribed smooth structure.
This does not smooth the bands. Classical input notes in SmoothVI.md. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology Geometric GraphBuild GraphBuild.Separation Band Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold

namespace External
/-- Two-dimensional Schoenflies, smoothing and the collar theorem.
One parametrized simple closed curve in a closed orientable surface. -/
axiom atlas_along_circle {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [PathConnectedSpace S] (o : ClosedOriented 2 S) (c : C(Cycle,S)) (e : IsClosedEmbedding c) :
    ∃ ch : ChartedSpace (Euc 2) S, letI := ch
      IsManifold (𝓡 2) ∞ S ∧ Nonempty (OrientedAtlas 2 S) ∧
      IsSmoothEmbedding 𝓘(ℝ,ℝ) (𝓡 2) ∞ c

/-- Three-dimensional smoothing of a two-sided collared submanifold.
The parametrization and target smooth structures are both fixed. -/
axiom smooth_bicollar {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
    [CompactSpace S] [CompactSpace X] [T2Space S] [T2Space X]
    [SecondCountableTopology S] [SecondCountableTopology X]
    [PathConnectedSpace S] [PathConnectedSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 3) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 3) ∞ X]
    (f : C(S,X)) (ef : IsClosedEmbedding f) (col : HasBicollar f) :
    ∃ (h : X ≃ₜ X) (H : (ContinuousMap.id X).Homotopy (homeoMap h)),
      (∀ t, ∃ u : X ≃ₜ X, ∀ z, H (t,z) = u z) ∧
      IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ((homeoMap h).comp f)

end External

namespace GraphBuild.Cyclic
open CategoryTheory
variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [SecondCountableTopology S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    [ch : ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N] [SecondCountableTopology N]
    {f : C(S,N)} {s : S} {g : ℕ}

/-- Tracking a whisker is essential when transferring the surface subgroup. -/
theorem whiskered_image {p q : C(S,N)} (s : S) (H : p.Homotopy q) :
    surfaceImage q s (H.evalAt s) = baseGroup p s := by
  have h : surfaceHom q s (H.evalAt s) = surfaceHom p s (Path.refl (p s)) := by
    apply MonoidHom.ext
    intro a
    rw [bare]
    apply End.ext
    let r := FundamentalGroupoid.fromPath ⟦H.evalAt s⟧
    change r ≫ (FundamentalGroup.map q s a).asHom ≫ inv r = _
    rw [← Category.assoc,← conjugate_eval s H a]
    simp [Category.assoc,r]
  unfold baseGroup surfaceImage
  rw [h]

end GraphBuild.Cyclic
end SurfaceConcordance
