import SurfaceConcordance.SevenLiftsFamily
import SurfaceConcordance.SevenRegion

/-! Connected covers of the actual iterated sums and compatible lifts
of the two actual terminal embeddings. The short product region and
its action on based loops are included in the conclusion. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Separation Exterior Cyclic
open Band Band.Family Filter Topology Set Geometric Manifold Sum.Glue Sum.Glue.Six
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false
attribute [local instance] sphereAtlas sphereManifold angularAtlas angularManifold productAtlas productManifold
variable {S : Type} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
variable {W : Type} [TopologicalSpace W] [ChartedSpace (Euc 4) W]

/-- The based cover extends the fixed product character and kills each
new summand. The isotopy fixes a single chosen lift of the common point. -/
def LiftsOfPair (v : S) (a b : C(S,W)) : Prop :=
  ∃ (m : ℕ) (R : Fin m → Type) (top : ∀ r, TopologicalSpace (R r)), letI := top
    ∃ h : ∀ r,T2Space (R r), letI := h
    ∃ (p : ∀ r,R r) (j : N × Ang → W) (K : Set (N × Ang))
      (Old : Subgroup (FundamentalGroup W (j (baseN,0))))
      (M : Sum.Decomposition W (j (baseN,0)) (N × Ang) (baseN,0) R p Old)
      (ψ : FundamentalGroup W (j (baseN,0)) →* Bit) (E : SubgroupCover (j (baseN,0)) ψ.ker),
      univ ×ˢ short ⊆ K ∧ InjOn j K ∧ (∀ z ∈ K, ContinuousAt j z) ∧
      CarriesLoops j K M.fillOld.into ∧ ExtendsProduct M ψ E ∧
      (∃ z : N, j (z,0) = a v) ∧
      ∃ ch : ChartedSpace (Euc 4) E.Total, letI := ch
        IsManifold (𝓡 4) ∞ E.Total ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ E.projection ∧
        ∃ (u w : C(S,E.Total)) (H : C(S × I,E.Total)),
          (E.projection : E.Total → W) ∘ u = a ∧ (E.projection : E.Total → W) ∘ w = b ∧
          IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ u ∧ IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ w ∧
          u v = w v ∧ (∀ t, H (v,t) = u v) ∧
          (∀ x, H (x,0) = u x) ∧ (∀ x, H (x,1) = w x) ∧
          ContMDiff (cyl 2) (𝓡 4) ∞ H ∧
          ∀ t, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun x => H (x,t))

variable {X : Type} [TopologicalSpace X] [ChartedSpace (Euc 4) X]

/-- Exactly the same sequences and prescribed endpoints as in Persists. -/
def CoverPersists (v : S) (M : Finset ℕ+ → C(S,X)) : Prop :=
  ∀ (L J : Finset ℕ+) (k : ℕ) (R : Fin k → Type)
    [t : ∀ r,TopologicalSpace (R r)] [h : ∀ r,T2Space (R r)]
    [co : ∀ r,ConnectedSpace (R r)] [ch : ∀ r,ChartedSpace (Euc 4) (R r)]
    [mf : ∀ r,IsManifold (𝓡 4) ∞ (R r)] [sc : ∀ r,SecondCountableTopology (R r)]
    (T : ∀ r, Disks 4 Unit (R r)) (ψ : Fin k → Sum.Glue.Rim ≃ₜ Sum.Glue.Rim),
    (∀ r, DiskSmooth (𝓡 4) ((T r).e ())) →
    ∀ (W : Type) [tw : TopologicalSpace W] [cw : ChartedSpace (Euc 4) W]
      [hw : T2Space W] [scw : SecondCountableTopology W]
      [con : ConnectedSpace W] [mw : IsManifold (𝓡 4) ∞ W],
      OrientedAtlas 4 W → ∀ (a b : C(S,W)),
      SmoothSequence (S:=fun _ : Bool => S) (fun i x => if i then M J x else M L x)
        k R T ψ W (fun i x => if i then b x else a x) → LiftsOfPair v a b

variable [T2Space S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    {m : ℕ} {R : Fin m → Type} [∀ r,TopologicalSpace (R r)] [∀ r,T2Space (R r)]
    {p : ∀ r,R r} {j : N × Ang → W} {K : Set (N × Ang)}
    {Old : Subgroup (FundamentalGroup W (j (baseN,0)))}
    {M : Sum.Decomposition W (j (baseN,0)) (N × Ang) (baseN,0) R p Old}
    {ψ : FundamentalGroup W (j (baseN,0)) →* Bit} {E : SubgroupCover (j (baseN,0)) ψ.ker}
    {g : C(S,W)} {eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g}
    {T : ℕ+ → Patch g} {d : Pairwise fun k l => Disjoint (range (T k).P) (range (T l).P)}
    {s : ∀ k,(T k).Smooth} {v : S}

theorem compatible_pair (incl : univ ×ˢ short ⊆ K)
    (inj : InjOn j K) (cont : ∀ z ∈ K, ContinuousAt j z)
    (loops : CarriesLoops j K M.fillOld.into) (ext : ExtendsProduct M ψ E)
    [ChartedSpace (Euc 4) E.Total] [IsManifold (𝓡 4) ∞ E.Total]
    (dp : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ E.projection)
    (lifts : CompatibleLifts E eg T d s v) (away : ∀ n, v ∉ (T n).active)
    (base : ∃ z : N,j (z,0) = g v) (L J : Finset ℕ+) :
    LiftsOfPair v (member T L d s eg) (member T J d s eg) := by
  obtain ⟨_,U,proj,emb,_,same,iso⟩ := lifts
  obtain ⟨H,over,src,dst,sm,all⟩ := iso L J
  obtain ⟨z,hz⟩ := base
  refine ⟨m,R,inferInstance,inferInstance,p,j,K,Old,M,ψ,E,incl,inj,cont,loops,ext,
    ⟨z,hz.trans (base_fixed T L L v away 0).symm⟩,inferInstance,inferInstance,dp,
    U L,U J,H,proj L,proj J,emb L,emb J,(same away L).trans (same away J).symm,?_,
    src,dst,sm,all⟩
  intro t
  have tr : ∀ r : I, E.projection (H (v,r)) = g v :=
    fun r => (over _).trans (base_fixed T L J v away r)
  exact (E.covering.const_of_comp (H.continuous.comp (continuous_const.prodMk continuous_id))
    (fun a b => (tr a).trans (tr b).symm) t 0).trans (src v)

end SurfaceConcordance.GraphBuild.Stabilize
