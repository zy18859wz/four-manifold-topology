import SurfaceConcordance.PrescribedHomotopy
import Mathlib.LinearAlgebra.Determinant

/-! An open proof target is a definition of a proposition. No proof or axiom of
the equivalence is declared. Its necessary implication and confinement have
separate proved declarations. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Manifold Set Topology
open scoped Manifold ContDiff
/-- A smooth oriented atlas on a boundaryless manifold. The transition from
chart e to chart d has positive Jacobian at every point in their common
domain. The family covers the manifold and belongs to the chosen maximal
smooth atlas. The particular positive atlas is irrelevant to the conclusion. -/
structure OrientedAtlas (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc n) M] where
  charts : Set (OpenPartialHomeomorph M (Euc n))
  compatible : charts ⊆ IsManifold.maximalAtlas (𝓡 n) ∞ M
  covers : ∀ x : M, ∃ e ∈ charts, x ∈ e.source
  positive : ∀ e ∈ charts, ∀ d ∈ charts, ∀ x ∈ e.source, x ∈ d.source →
    0 < LinearMap.det (fderiv ℝ (d ∘ e.symm) (e x)).toLinearMap

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [ConnectedSpace S] [ConnectedSpace X] {f g : C(S,X)}

/-- The mathematical statement of Theorem 1.1. The source and target are
closed, connected and oriented, and the homotopy and both smooth embedding
maps are prescribed before either side of the equivalence is tested. -/
def ProductCriterion [CompactSpace X] (_oS : OrientedAtlas 2 S) (_oX : OrientedAtlas 4 X)
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (H : f.Homotopy g) (base : S) {x : X} (b : Path x (f base)) : Prop :=
  let vanishes := continuousQ (prescribedTrack H) ef.isEmbedding.injective eg.isEmbedding.injective
    ef.contMDiff eg.contMDiff base b = 0
  (vanishes ↔ Nonempty (ProductDeformation H)) ∧
    (vanishes → ∀ U : Set ℝ, IsOpen U → U.OrdConnected → 0 ∈ U →
      ∃ D : ProductDeformation H, ∀ r t z, (D.family (r,t,z)).2 ∈ U)

/-- What remains of the criterion is exactly the sufficiency implication.
This reduction does not assume or prove that implication. -/
theorem productCriterion_iff_sufficiency [CompactSpace X] (oS : OrientedAtlas 2 S) (oX : OrientedAtlas 4 X)
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (H : f.Homotopy g) (base : S) {x : X} (b : Path x (f base)) :
    ProductCriterion oS oX ef eg H base b ↔
      (continuousQ (prescribedTrack H) ef.isEmbedding.injective eg.isEmbedding.injective
        ef.contMDiff eg.contMDiff base b = 0 → Nonempty (ProductDeformation H)) := by
  constructor
  · exact fun h => h.1.mp
  · intro suff
    refine ⟨⟨suff,q_zero_of_product_isotopy H ef eg base b⟩,?_⟩
    intro hv U hu _ h0
    exact (suff hv).elim (fun D => D.confined U (hu.mem_nhds h0))
end SurfaceConcordance.Geometric
