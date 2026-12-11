import SurfaceConcordance.GlueSixFamily
import SurfaceConcordance.GlueSixTopology
import SurfaceConcordance.GlueSixProduct

/-! The connected smooth double cover and its atlas are selected once,
before the quantifiers over surfaces, band systems and finite subsets. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open Band Band.Family Manifold

theorem product_onto : Function.Surjective productBit :=
  onto_of_odd productBit (coreProduct 0) (product_odd 0)

theorem uniform {W : Type*} [TopologicalSpace W] [T2Space W]
    [ConnectedSpace W] [SecondCountableTopology W] [ChartedSpace (Euc 4) W]
    [IsManifold (𝓡 4) ∞ W] {x : W} (χ : FundamentalGroup W x →* Bit)
    (onto : Function.Surjective χ) :
    ∃ D : SubgroupCover x χ.ker,
    (∀ y : W,Nat.card ((D.projection : D.Total → W) ⁻¹' {y}) = 2) ∧
    T2Space D.Total ∧ SecondCountableTopology D.Total ∧
    ∃ ch : ChartedSpace (Euc 4) D.Total, letI := ch
    IsManifold (𝓡 4) ∞ D.Total ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ D.projection ∧
    ∀ {S M : Type*} [TopologicalSpace S] [TopologicalSpace M] [T2Space S]
      [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
      [SecondCountableTopology S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
      {f : C(S,W)} (B : ℕ+ → Band.Patch f)
      (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
      (sm : ∀ i, (B i).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
      (s : S) (a : Path x (f s)), surfaceImage f s a ≤ χ.ker →
      (∀ n, ∃ (e : C(M × ℝ,W)) (b : Band.Cylinder → M) (O : Set W)
       (t : FundamentalGroup W x), Adapted (B n) e b O ∧
         Band.IsCore e b (ContinuousMap.id W) f s a t ∧ χ t = oddBit) →
      ∃ U : Finset ℕ+ → C(S,D.Total),
      (∀ L, (D.projection : D.Total → W) ∘ U L = member B L disj sm ef) ∧
      U ∅ s = (preferredPoint D.projection D.covering D.point f s (a.cast D.over rfl)).val ∧
      ∀ L R, ∃ A : C(S × I,D.Total), (∀ z,D.projection (A z) = draw B L R z) ∧
        (∀ z, A (z,0) = U L z) ∧ (∀ z, A (z,1) = U R z) ∧
        ContMDiff (cyl 2) (𝓡 4) ∞ A ∧
        ∀ r, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun z => A (z,r)) := by
  obtain ⟨D⟩ := chart_subgroupCover (𝓡 4) x χ.ker
  obtain ⟨two,t,sc,ch,smD,dp⟩ := smooth_double χ onto D
  letI := ch
  refine ⟨D,two,t,sc,ch,smD,dp,?_⟩
  intro S M topS topM sep chart smS compact count pc lpc f B disj sm ef s a kill core
  exact preferred_family B disj sm ef (ContinuousMap.id W) s a χ D kill core
    IsSmoothEmbedding.id dp

end SurfaceConcordance.Sum.Glue.Six
