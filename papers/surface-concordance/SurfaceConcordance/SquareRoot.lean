import SurfaceConcordance.ProductStatement

/-! The unconditional vanishing assertion used in Corollary 3.4 and its
deduction from the remaining implication of Theorem 1.1. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Manifold Set Topology
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [ConnectedSpace S] [ConnectedSpace X] {f g : C(S,X)}
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (base : S) {x : X} (b : Path x (f base))

theorem q_zero_of_squareRootClosed (square : SquareRootClosed (surfaceImage f base b)) (H : f.Homotopy g) :
    continuousQ (prescribedTrack H) ef.isEmbedding.injective eg.isEmbedding.injective
      ef.contMDiff eg.contMDiff base b = 0 := vector_eq_zero_of_squareRootClosed _ square _

theorem corollary34_of_criterion [CompactSpace X] (oS : OrientedAtlas 2 S) (oX : OrientedAtlas 4 X)
    (square : SquareRootClosed (surfaceImage f base b))
    (criterion : ∀ H : f.Homotopy g, ProductCriterion oS oX ef eg H base b) :
    ∀ (H : f.Homotopy g) (U : Set ℝ), IsOpen U → U.OrdConnected → 0 ∈ U →
      ∃ D : ProductDeformation H, ∀ r t z, (D.family (r,t,z)).2 ∈ U := fun H =>
  (criterion H).2 (q_zero_of_squareRootClosed ef eg base b square H)
end SurfaceConcordance.Geometric
