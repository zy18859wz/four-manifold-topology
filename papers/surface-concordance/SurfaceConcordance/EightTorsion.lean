import SurfaceConcordance.EightGraphMain
import SurfaceConcordance.EightQiaoProduct

/-! The two ambient groups in the introduction, before further sums. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Geometric Separation
open scoped ContDiff Manifold
set_option Elab.async false
set_option maxHeartbeats 1100000

theorem product_torsion_free (x : N × Ang) (g : FundamentalGroup (N × Ang) x)
    (k : ℕ) (hk : 0 < k) (h : g ^ k = 1) : g = 1 := by
  let e := Qiao.Full.projections x
  have he : (e g) ^ k = 1 := by rw [← map_pow,h,map_one]
  apply e.injective
  rw [map_one]
  apply Prod.ext
  · exact double_torsion_free _ _ k hk (congrArg Prod.fst he)
  · have h₂ : (e g).2 ^ k = 1 := congrArg Prod.snd he
    exact eq_of_pow_eq_pow_of_commute hk.ne' (Commute.one_right _) (h₂.trans (one_pow k).symm)

theorem stabilized_torsion_free {W : Type} [TopologicalSpace W] [ConnectedSpace W]
    [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W] {w : W}
    (φ : FundamentalGroup (N × Ang) (baseN,0) ≃* FundamentalGroup W w)
    (y : W) (g : FundamentalGroup W y) (k : ℕ) (hk : 0 < k) (h : g ^ k = 1) : g = 1 := by
  letI := chart_pathConnected (M:=W) (𝓡 4)
  let e := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y w).trans φ.symm
  apply e.injective
  rw [map_one]
  exact product_torsion_free _ _ k hk (by rw [← map_pow,h,map_one])

end SurfaceConcordance.GraphBuild.Stabilize
