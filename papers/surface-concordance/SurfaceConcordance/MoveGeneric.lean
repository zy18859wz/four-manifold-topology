import SurfaceConcordance.MoveSheets
import SurfaceConcordance.MoveNormal

/-! The full track satisfies the project's diagonal transversality condition. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}

namespace Patch
variable (B : Patch f) [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [T2Space S] (h : B.Smooth) (ef : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)

theorem smooth_graphs : ContDiff ℝ ∞ pos ∧ ContDiff ℝ ∞ neg := by
  have sc := cutoff_smooth
  have a : ContDiff ℝ ∞ (normalHeight cutoff 1 1) := by
    unfold normalHeight residual
    fun_prop
  exact ⟨contDiff_id.prodMk a, contDiff_id.prodMk a.neg⟩

theorem generic : Generic (B.track (B.smooth h ef.contMDiff).continuous) := by
  let c := (B.smooth h ef.contMDiff).continuous
  have sm : ContMDiff (cyl 2) (cyl 4) ∞ (B.track c).map :=
    (B.smooth h ef.contMDiff).prodMk contMDiff_snd
  refine ⟨sm,?_⟩
  rintro ⟨⟨z,w⟩,hh⟩
  obtain ⟨u,rfl,rfl⟩ := (B.pair_iff c ef.isEmbedding.injective z w).mp hh
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective u
  have k := mapped_normal sm (B.smooth_first h x) (B.smooth_second h x) (B.smooth_target h x)
    (smooth_graphs.1.contDiffAt) (smooth_graphs.2.contDiffAt) (pos_zero x) (neg_zero x)
    (B.first_formula c x) (B.second_formula c x) (B.target_onto h x)
    (model_track_transverse (by norm_num) (by norm_num) x)
  rw [B.first,B.second] at k
  exact k

end Patch
end SurfaceConcordance.Band
