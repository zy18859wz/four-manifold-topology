import SurfaceConcordance.EightJSJDistance
import SurfaceConcordance.BandSixCircle

/-! Smooth structures on the actual genus-one complement and on the
actual product piece. No assertion that an arbitrary atlas on N makes
the original topological seam parametrizations smooth. -/
noncomputable section
namespace SurfaceConcordance.External
open Geometric GraphBuild GraphBuild.Cut
open scoped ContDiff Manifold

/-- Surface smoothing with boundary, restricted to two deleted disks. -/
axiom smooth_punctured_surface {R : Type} [TopologicalSpace R] [T2Space R]
    [CompactSpace R] {g : ℕ} (h : TwicePunctured R g) :
    ∃ ch : ChartedSpace (EuclideanHalfSpace 2) R, letI := ch
      ∃ sm : IsManifold (𝓡∂ 2) ∞ R, letI := sm
        letI := SmoothInterior.euclidean (𝓡∂ 2) R
        Nonempty (OrientedAtlas 2 (SmoothInterior.space (𝓡∂ 2) R))

/-- Uniqueness of smoothing for compact 3-manifolds with boundary,
written between the half-space model and the product half-space model. -/
axiom diffeo_of_homeo_dim_three {M S L : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [TopologicalSpace L] [T2Space L] [CompactSpace L]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [ChartedSpace ℝ L] [IsManifold 𝓘(ℝ,ℝ) ∞ L]
    (e : M ≃ₜ S × L) :
    Nonempty (Diffeomorph (𝓡∂ 3) ((𝓡∂ 2).prod 𝓘(ℝ,ℝ)) M (S × L) ∞)

end SurfaceConcordance.External
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Separation
attribute [local instance] angularAtlas angularManifold

/-- A smooth oriented base, a smooth piece with the prescribed
boundary, and a diffeomorphism to the product. Also independent of
which smooth structures with boundary are used. -/
def SmoothProduct (M R : Type) [TopologicalSpace M] [TopologicalSpace R] (B : Set M) : Prop :=
  OrientedBody M B ∧
  (∃ ch : ChartedSpace (EuclideanHalfSpace 2) R, letI := ch
    ∃ sm : IsManifold (𝓡∂ 2) ∞ R, letI := sm
      letI := SmoothInterior.euclidean (𝓡∂ 2) R
      Nonempty (OrientedAtlas 2 (SmoothInterior.space (𝓡∂ 2) R))) ∧
  ∀ [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [ChartedSpace (EuclideanHalfSpace 2) R] [IsManifold (𝓡∂ 2) ∞ R],
    Nonempty (Diffeomorph (𝓡∂ 3) ((𝓡∂ 2).prod 𝓘(ℝ,ℝ)) M (R × Cycle) ∞)

theorem smooth_product :
    SmoothProduct ↥(range piece) ↥outside (Subtype.val ⁻¹' other) := by
  letI : CompactSpace ↥(range piece) :=
    isCompact_iff_compactSpace.mp (isCompact_range piece.continuous)
  refine ⟨bodies.1,External.smooth_punctured_surface outside_genus,?_⟩
  intro ch sm ch' sm'
  exact External.diffeo_of_homeo_dim_three outsideProduct.symm

end SurfaceConcordance.GraphBuild.Cut
