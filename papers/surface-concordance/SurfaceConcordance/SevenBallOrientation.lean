import SurfaceConcordance.SevenBallAtlas

/-! Product orientations for the smooth additive circle and the two
round factors. The atlas condition below allows a real line model. -/
noncomputable section
namespace SurfaceConcordance
open Band Set Filter Topology Geometric Manifold Exterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace GraphBuild.Stabilize

def PositiveCharts (E X : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] : Prop :=
  ∃ A : Set (OpenPartialHomeomorph X E), A ⊆ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ X ∧
    (∀ x, ∃ e ∈ A, x ∈ e.source) ∧
    ∀ e ∈ A, ∀ d ∈ A, ∀ x ∈ e.source, x ∈ d.source →
      0 < LinearMap.det (fderiv ℝ (d ∘ e.symm) (e x)).toLinearMap

theorem positiveCharts {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Euc n) X]
    (o : OrientedAtlas n X) : PositiveCharts (Euc n) X :=
  ⟨o.charts,o.compatible,o.covers,o.positive⟩

end GraphBuild.Stabilize
open GraphBuild.Stabilize

/-- Lee, Introduction to Smooth Manifolds, 2nd ed., Prop. 15.6, 15.7,
15.15. Product orientation transported by a specified diffeomorphism. -/
axiom External.product_positive_atlas {E F X Y W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {n : ℕ} [ChartedSpace (Euc n) W] [IsManifold (𝓡 n) ∞ W]
    (x : PositiveCharts E X) (y : PositiveCharts F Y)
    (d : Diffeomorph (𝓘(ℝ,E).prod 𝓘(ℝ,F)) (𝓡 n) (X × Y) W ∞) :
    Nonempty (OrientedAtlas n W)

/-- Lee, ibid., Prop. 15.6, 15.21 and Example 15.22. -/
axiom External.round_positive_atlas : Nonempty (OrientedAtlas 2 Round)

namespace GraphBuild.Stabilize
open Separation
attribute [local instance] angularAtlas angularManifold productAtlas productManifold
  sphereAtlas sphereManifold

theorem circle_positive : PositiveCharts ℝ Ang := by
  refine ⟨range angleChart,IsManifold.subset_maximalAtlas,
    fun x => ⟨_,mem_range_self x,chart_mem x⟩,?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ u ux uy
  let r := angleChart x u
  have hr : angle r ∈ (angleChart y).source := by
    rw [← chart_angle x,(angleChart x).left_inv ux]
    exact uy
  have ca : Continuous angle := (AddCircle.isCoveringMap_coe (1:ℝ)).continuous
  have ag : ∀ᶠ t in 𝓝 r, ((angleChart y (angle t) : ℝ) : Ang) = ((id t : ℝ) : Ang) := by
    filter_upwards [ca.continuousAt.preimage_mem_nhds ((angleChart y).open_source.mem_nhds hr)] with t ht
    change angle (angleChart y (angle t)) = angle t
    simpa only [chart_angle] using (angleChart y).left_inv (show angle t ∈ (angleChart y).source from ht)
  obtain ⟨d,e⟩ := local_lift_translation
    (((angleChart y).continuousAt hr).comp ca.continuousAt) continuousAt_id ag
  have e' : (angleChart y) ∘ angle =ᶠ[𝓝 r] fun t => id t + d := e
  rw [chart_angle x,e'.fderiv_eq,fderiv_add_const,fderiv_id]
  change 0 < LinearMap.det (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  rw [LinearMap.det_id]
  exact zero_lt_one

theorem angular_product {P : Type} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace (Euc 3) P] [IsManifold (𝓡 3) ∞ P] (o : OrientedAtlas 3 P) :
    Nonempty (OrientedAtlas 4 (P × Ang)) :=
  External.product_positive_atlas (positiveCharts o) circle_positive productEquiv

theorem sphere_product : Nonempty (OrientedAtlas 4 PairSpace) := by
  obtain ⟨o⟩ := External.round_positive_atlas
  exact External.product_positive_atlas (positiveCharts o) (positiveCharts o) sphereEquiv

theorem round_connected : PathConnectedSpace Round := by
  have h : 1 < Module.rank ℝ (Euc 3) := by
    rw [← Module.finrank_eq_rank]
    simp [Euc]
  exact isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere h 0 (by norm_num))

end GraphBuild.Stabilize
end SurfaceConcordance
