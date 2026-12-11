import SurfaceConcordance.SevenPresented
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology SmoothInterior Manifold
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]

def place (x : W) : space (𝓡 4) W := ⟨x,BoundarylessManifold.isInteriorPoint⟩

def fullInterior (W : Type*) [TopologicalSpace W] [ChartedSpace (Euc 4) W]
    [IsManifold (𝓡 4) ∞ W] :
    letI := euclidean (𝓡 4) W
    Diffeomorph (𝓡 4) (𝓡 4) W (space (𝓡 4) W) ∞ := by
  letI := euclidean (𝓡 4) W
  letI := manifold (𝓡 4) W
  refine ⟨⟨place,Subtype.val,fun _ => rfl,fun _ => rfl⟩,?_,?_⟩
  · intro x
    refine contMDiffAt_iff_target.mpr ⟨(continuous_id.subtype_mk _).continuousAt,?_⟩
    exact contMDiffAt_extChartAt (I:=𝓡 4) (x:=x)
  · intro x
    refine contMDiffAt_iff_target.mpr ⟨continuous_subtype_val.continuousAt,?_⟩
    exact contMDiffAt_extChartAt (I:=𝓡 4) (x:=x)

theorem into_whole {Z : Type*} [TopologicalSpace Z] [ChartedSpace (Euc 4) Z]
    (j : Z → W) (K : Set Z) (inj : InjOn j K)
    (loc : ∀ z ∈ K, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j z) :
    letI := euclidean (𝓡 4) W
    InjOn (place ∘ j) K ∧ ∀ z ∈ K, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (place ∘ j) z := by
  letI := euclidean (𝓡 4) W
  exact ⟨fun _ a _ b e => inj a b (congrArg Subtype.val e),
    fun z hz => (loc z hz).comp (K:=𝓡 4) (P:=space (𝓡 4) W)
      ((fullInterior W).isLocalDiffeomorph _)⟩

end SurfaceConcordance.Sum.Glue.Six
