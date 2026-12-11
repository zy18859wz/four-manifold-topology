import SurfaceConcordance.SevenCoveredOriginal

/-! The lifted isotopy after the first sphere-product stabilization and
any subsequent connected sums. The access paths detour around the
replacement disk without changing their prescribed homotopy classes. -/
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
variable {X : Type} [TopologicalSpace X] [ChartedSpace (Euc 4) X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [IsManifold (𝓡 4) ∞ X]
    {A : N × Ang → X} {δ : Disks 4 Unit (N × Ang)} {τ : Disks 4 Unit PairSpace}
    {rimMap : Rim4 ≃ₜ Rim4} {d : C(Round,X)} {old F : C(S,X)} {O : Set S}
    {E : ℕ+ → Patch F}

theorem stabilized_cover_persists
    (G : Step X δ τ rimMap) (eδ : Extension δ) (eτ : Extension τ)
    (l : ExteriorMap δ G.base A) (av : ∀ z ∈ range (δ.e ()), z.2 ∉ closedArc)
    (hd : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d)
    (detect : DetectsAt (f v) χ) (ker : baseGroup f v ≤ χ.ker)
    (refl : ∀ n, χ (t n) = DihedralGroup.sr (n:=0) (-serial n : ℤ))
    (wit : SpatialWitness ef Z v t C B disj sm D)
    (eqo : ∀ z,old z = A (f z,0)) (vs : v ∉ O) (small : O ⊆ f ⁻¹' interior Z)
    (paths : ∀ x y : S,x ∉ O → y ∉ O → ∀ h : Path x y,∃ k : Path x y,
      h.Homotopic k ∧ ∀ r,F (k r) = old (k r))
    (patches : ∀ n,(E n).j = (B n).j ∧ (E n).active = (B n).active ∧
      ∀ z,(E n).P z = A ((B n).P z))
    (eF : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F)
    (de : Pairwise fun l k => Disjoint (range (E l).P) (range (E k).P))
    (se : ∀ n,(E n).Smooth) :
    CoverPersists v (fun L => member E L de se eF) := by
  intro L J k R top haus conn atlas mani sc T ψ smooth W tw cw hw scw con mw orient a b seq
  let p := fun r => Classical.choice (inferInstance : Nonempty (R r))
  obtain ⟨K,V,j,off,wide,sub,fv,inside,_,ok,left,right⟩ :=
    stabilized_region G eδ eτ l av hd wit patches eF de se L J p smooth a b seq
  have ca (z) (hz : z ∈ K) := (l z (off hz)).2.contMDiffAt.continuousAt
  have ci : ContinuousOn A K := fun z hz => (ca z hz).continuousWithinAt
  obtain ⟨m,H,Old,M,loops⟩ := ok.factor sub ci
    (wide ⟨mem_univ _,short_arc.2.1⟩) (rfl : j (A (baseN,0)) = _)
  obtain ⟨η,Y,ext⟩ := extend_product_cover M
  have incl (z) (hz : z ∈ K) : A z ∈ V := sub (mem_image_of_mem A hz)
  have mono : InjOn (j ∘ A) K := fun _ hx _ hy e =>
    l.inj G.left.injective (off hx) (off hy) (ok.1 (incl _ hx) (incl _ hy) e)
  have cont (z) (hz : z ∈ K) : ContinuousAt (j ∘ A) z :=
    (ok.2.1 _ (incl z hz)).contMDiffAt.continuousAt.comp (ca z hz)
  let g := protectedMap j V ok.2.1 F fv
  obtain ⟨eg,Q,dq,sq,carry,atMember,_⟩ :=
    protected_family j V ok.1 ok.2.1 E de se eF fv inside
  have acc : AccessOff (zero f) g (j ∘ A) v O := by
    intro z hz u
    obtain ⟨r,hr,h⟩ := paths v z vs hz u
    exact ⟨r,hr,fun t => congrArg j ((h t).trans (eqo _)).symm⟩
  have base : (j ∘ A) (zero f v) = g v := by
    obtain ⟨r,_,h⟩ := acc v vs (Path.refl v)
    simpa only [r.source] using h 0
  have avoid (n) : Disjoint (range (B n).j) O :=
    disjoint_left.mpr fun _ hx h => (wit.2.1 n (inP B hx)).1 (interior_subset (small h))
  have away (n) : v ∉ (Q n).active := by
    rw [(carry n).2.1,(patches n).2.1]
    exact wit.1 n
  have el : member Q L dq sq eg = a :=
    ContinuousMap.ext fun x => (atMember L x).trans (left x)
  have er : member Q J dq sq eg = b :=
    ContinuousMap.ext fun x => (atMember J x).trans (right x)
  obtain ⟨tY,scY,chY,mY,dp⟩ := ext.2.2.2.2.2
  letI := tY
  letI := scY
  letI := chY
  letI := mY
  have lift := stabilized_lifts detect ker refl wit (j ∘ A) K wide cont rfl M.fillOld.into
    loops η ext.1 Y dp eg Q dq sq O vs avoid acc
    (fun n z => ((carry n).2.2 z).trans (congrArg j ((patches n).2.2 z)))
  rw [← el,← er]
  exact compatible_pair wide mono cont loops ext dp lift away ⟨f v,base⟩ L J

end SurfaceConcordance.GraphBuild.Stabilize
