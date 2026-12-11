import SurfaceConcordance.EightUniformCompared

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
variable [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N] [SecondCountableTopology N]
    {f : C(S,N)} {ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f} {Z : Set N} {v : S}
    {χ : FundamentalGroup N (f v) →* DihedralGroup 0} {t : ℕ → FundamentalGroup N (f v)}
    {C : SubgroupCover (zero f v) (baseGroup (zero f) v)} {B : ℕ+ → Patch (zero f)}
    {disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P)}
    {sm : ∀ n, (B n).Smooth} {D : ℕ+ ↪ Coordinate (baseGroup (zero f) v)}

variable {W : Type} [TopologicalSpace W] [ChartedSpace (Euc 4) W] [T2Space W]
    [SecondCountableTopology W] [ConnectedSpace W] [IsManifold (𝓡 4) ∞ W]
    {k : ℕ} {R : Fin k → Type} [∀ r,TopologicalSpace (R r)] [∀ r,T2Space (R r)]
    [∀ r,ConnectedSpace (R r)] [∀ r,ChartedSpace (Euc 4) (R r)]
    [∀ r,IsManifold (𝓡 4) ∞ (R r)] [∀ r,SecondCountableTopology (R r)]
    {T : ∀ r,Disks 4 Unit (R r)} {ψ : Fin k → Sum.Glue.Rim ≃ₜ Sum.Glue.Rim}
open Sum.Glue.Six.History
theorem original_compared
    (detect : DetectsAt (f v) χ) (ker : baseGroup f v ≤ χ.ker)
    (refl : ∀ n, χ (t n) = DihedralGroup.sr (n:=0) (-serial n : ℤ))
    (wit : SpatialWitness ef Z v t C B disj sm D) 
    (H : History (N × Ang) k R T ψ W) {c : C(W,N × Ang)} (hc : H.Retracts c)
    (L J : Finset ℕ+) (p : ∀ r,R r) (smooth : ∀ r, DiskSmooth (𝓡 4) ((T r).e ()))
    (a b : C(S,W))
    (ad : H.Admits (S:=fun _ : Bool => S) (fun i x => if i then
      member B J disj sm (zero_embedding ef) x else member B L disj sm (zero_embedding ef) x)
      (fun i x => if i then b x else a x)) :
    LiftsCompared productBit c v a b := by
  let ε := zero_embedding ef
  let K : Set (N × Ang) := univ ×ˢ closedArc
  have cl : IsClosed K := isClosed_univ.prod arc_closed
  have proper : K ≠ univ := by
    intro eq
    exact half_off (show (baseN,half) ∈ K by rw [eq]; exact mem_univ _).2
  have wide : univ ×ˢ short ⊆ K := fun _ h => ⟨h.1,arc_contains h.2⟩
  have mem (A : Finset ℕ+) (x : S) : member B A disj sm ε x ∈ K :=
    wide ⟨mem_univ _,(wit.2.2.2.2.2.2.1 A x).1⟩
  have contains (i : Bool) (x : S) :
      (if i then member B J disj sm ε x else member B L disj sm ε x) ∈ K := by
    cases i
    · exact mem L x
    · exact mem J x
  obtain ⟨j,inj,loc,fix,Old,M,_,_,_,_,loops,_,comparison⟩ :=
    H.comparison hc ad p smooth K cl proper contains (baseN,0) (wide ⟨mem_univ _,short_arc.2.1⟩)
  obtain ⟨δ,E,ext⟩ := extend_product_cover M
  have cont (z) (hz : z ∈ K) := (loc z hz).contMDiffAt.continuousAt
  have sub : range (zero f) ⊆ K := by
    rintro _ ⟨x,rfl⟩
    exact wide ⟨mem_univ _,short_arc.2.1⟩
  have inside (n) : range (B n).P ⊆ K := fun _ hz => wide ⟨mem_univ _,(wit.2.1 n hz).2⟩
  let g := protectedMap j K loc (zero f) sub
  obtain ⟨eg,Q,dq,sq,carry,atMember,_⟩ :=
    protected_family j K inj loc B disj sm ε sub inside
  have acc : AccessOff (zero f) g j v ∅ :=
    fun _ _ η => ⟨η,Path.Homotopic.refl _,fun _ => rfl⟩
  have away (n) : v ∉ (Q n).active := by rw [(carry n).2.1]; exact wit.1 n
  have el : member Q L dq sq eg = a :=
    ContinuousMap.ext fun x => (atMember L x).trans (fix false x)
  have er : member Q J dq sq eg = b :=
    ContinuousMap.ext fun x => (atMember J x).trans (fix true x)
  obtain ⟨tE,scE,chE,mE,dp⟩ := ext.2.2.2.2.2
  letI := tE
  letI := scE
  letI := chE
  letI := mE
  have lift := stabilized_lifts detect ker refl wit j K wide cont rfl M.fillOld.into loops δ
    ext.1 E dp eg Q dq sq ∅ (notMem_empty _) (fun _ => disjoint_empty _) acc
    (fun n => (carry n).2.2)
  rw [← el,← er]
  exact compatible_compared productBit c wide inj cont loops ext dp
    (comparison productBit δ ext.1 ext.2.1) lift away ⟨f v,rfl⟩ L J

end SurfaceConcordance.GraphBuild.Stabilize

