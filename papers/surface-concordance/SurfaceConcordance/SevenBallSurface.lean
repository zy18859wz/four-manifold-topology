import SurfaceConcordance.SevenBallGlue

/-! Smooth surfaces in an open exterior survive the gluing. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Set Filter Topology Geometric Manifold Exterior Sum.Glue
open scoped Manifold ContDiff
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold

variable {X W S : Type} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace S]
    [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 4) W] [ChartedSpace (Euc 2) S]
    [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 4) ∞ W] [IsManifold (𝓡 2) ∞ S]
    [T2Space W] [SecondCountableTopology W] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S]

theorem ExteriorMap.map_surface {D : Disks 4 Unit X} {q : D.remains → W} {i : X → W}
    (m : ExteriorMap D q i) (hq : Function.Injective q)
    {f : C(S,X)} (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (av : ∀ x, f x ∉ range (D.e ())) : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (i ∘ f) := by
  have sm : ContMDiff (𝓡 2) (𝓡 4) ∞ (i ∘ f) := fun x =>
    (m _ (av x)).2.contMDiffAt.comp x (ef.contMDiff x)
  have hi : Function.Injective (i ∘ f) := fun x y e =>
    ef.isEmbedding.injective (m.inj hq (av x) (av y) e)
  refine ⟨?_,(sm.continuous.isClosedEmbedding hi).isEmbedding⟩
  apply IsImmersionOfComplement.isImmersion (F:=Euc 2)
  intro x
  apply External.interior_rank (𝓡 2) (𝓡 4) (Euc 2) (by simp [Euc]) _ x
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint (Eventually.of_forall sm)
  have p := (m _ (av x)).2
  rw [mfderiv_comp x (p.mdifferentiableAt (by simp)) (ef.contMDiff.mdifferentiable (by simp) x)]
  exact (p.mfderivToContinuousLinearEquiv (by simp)).injective.comp
    (ef.isImmersion.mfderiv_injective (by simp) x)

end SurfaceConcordance.GraphBuild.Stabilize
