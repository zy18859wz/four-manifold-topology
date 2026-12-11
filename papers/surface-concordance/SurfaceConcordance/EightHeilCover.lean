import SurfaceConcordance.SevenOriginalCover
import SurfaceConcordance.EightHeilOriginal

/-! Corrected dependency path for SevenOriginalCover. See docs/HeilVIII.md. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology Geometric GraphBuild GraphBuild.Separation Band Manifold
open GraphBuild.Cyclic
open scoped ContDiff Manifold
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold

namespace GraphBuild.Cyclic
open Band.Family Filter
open scoped symmDiff
attribute [local instance] productAtlas productManifold

/-- The atlas of the graph manifold and that of the explicit double
cover of the product are both chosen before the genus. -/
theorem original_and_cover_one_graph_checked :
    CompactSpace N ∧ T2Space N ∧ PathConnectedSpace N ∧ SecondCountableTopology N ∧
    HasContractibleCover N ∧ HasCircleSplitting N ∧ HasContractibleCover (N × Cycle) ∧
    (∀ (x : N) (γ : FundamentalGroup N x) (k : ℕ), 0 < k → γ ^ k = 1 → γ = 1) ∧
    ∃ chN : ChartedSpace (Euc 3) N, letI := chN
      ∃ sm : IsManifold (𝓡 3) ∞ N, letI := sm
      ∃ sc : SecondCountableTopology N, letI := sc
        Nonempty (OrientedAtlas 3 N) ∧ PathConnectedSpace (LiftN × Cycle) ∧
        T2Space (LiftN × Cycle) ∧ SecondCountableTopology (LiftN × Cycle) ∧
        IsCoveringMap productProjection ∧ (∀ y, Nat.card (productProjection ⁻¹' {y}) = 2) ∧
        ∃ ch : ChartedSpace (Euc 4) (LiftN × Cycle), letI := ch
          IsManifold (𝓡 4) ∞ (LiftN × Cycle) ∧
          IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ productProjection ∧
          ∀ g, 0 < g → OriginalWithLiftsAt g := by
  obtain ⟨comp,haus,pc,count,asp,spl,yasp,tf,chN,sm,sc,o,all⟩ := original_one_graph_checked
  letI := chN
  letI := sm
  letI := sc
  obtain ⟨conn,t,scE,hp,two,ch,sE,dp⟩ := fixed_smooth_cover
  letI := ch
  letI := sE
  letI := scE
  exact ⟨comp,haus,pc,count,asp,spl,yasp,tf,chN,sm,sc,o,conn,t,scE,hp,two,ch,sE,dp,
    fun g hg => original_with_lifts_at dp (all g hg)⟩

end GraphBuild.Cyclic
end SurfaceConcordance
