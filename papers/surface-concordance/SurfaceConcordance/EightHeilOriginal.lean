import SurfaceConcordance.SevenOriginal
import SurfaceConcordance.EightHeilSurfaces
import SurfaceConcordance.EightHeilWitness

/-! Corrected dependency path for SevenOriginal. See docs/HeilVIII.md. -/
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

theorem original_at_checked [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N]
    [SecondCountableTopology N] (onN : OrientedAtlas 3 N) (g : ℕ) (hg : 0 < g) :
    OriginalAt g := by
  obtain ⟨S,top,haus,comp,pc,sc,ch,sm,⟨os⟩,gen,f,ef,sep,pi,lift,s,Z,c,b,t,χ,hz,
    base,_,_,_,away,neat,_,hit,core,det,ker,refl,_,out,dist⟩ := neat_surfaces_checked onN g hg
  letI := top
  letI := haus
  letI := comp
  letI := pc
  letI := sc
  letI := ch
  letI := sm
  haveI lp : LocallyPathConnectedSpace S := chart_locallyPathConnected (𝓡 2)
  obtain ⟨C,B,disj,smooth,D,wit⟩ :=
    seven_family_at ef onN Z hz s base b neat away (fun n => (hit n).trans (hit 0).symm)
      t core out dist
  exact ⟨S,top,lp,haus,comp,pc,sc,ch,sm,⟨os⟩,gen,f,ef,sep,pi,lift,s,Z,t,χ,hz,base,
    det,ker,refl,C,B,disj,smooth,D,wit,
    Rotate.witness_theorem_checked os onN double_aspherical sep hg (gen s) (pi s) wit⟩

/-- Theorem 1.2(i) and the original-ambient case of (iii). -/
theorem original_one_graph_checked :
    CompactSpace N ∧ T2Space N ∧ PathConnectedSpace N ∧ SecondCountableTopology N ∧
    HasContractibleCover N ∧ HasCircleSplitting N ∧ HasContractibleCover (N × Cycle) ∧
    (∀ (x : N) (γ : FundamentalGroup N x) (k : ℕ), 0 < k → γ ^ k = 1 → γ = 1) ∧
    ∃ chN : ChartedSpace (Euc 3) N, letI := chN
      ∃ sm : IsManifold (𝓡 3) ∞ N, letI := sm
      ∃ sc : SecondCountableTopology N, letI := sc
      Nonempty (OrientedAtlas 3 N) ∧ ∀ g, 0 < g → OriginalAt g := by
  obtain ⟨count,ch,sm,⟨o⟩⟩ := double_oriented
  letI := count
  letI := ch
  letI := sm
  exact ⟨inferInstance,inferInstance,inferInstance,count,double_aspherical,circle_splitting,
    y_aspherical,double_torsion_free,ch,sm,count,⟨o⟩,original_at_checked o⟩

end GraphBuild.Cyclic
end SurfaceConcordance
