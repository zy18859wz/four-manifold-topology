import SurfaceConcordance.SevenPlane
import SurfaceConcordance.SevenMoved
import SurfaceConcordance.SevenWholeProducts
import SurfaceConcordance.SevenPatchFamily
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open SmoothInterior CircleCount
open Band Band.Family Filter Topology Set Geometric Manifold Sum.Glue Sum.Glue.Six
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold productAtlas productManifold
variable {S P : Type} [TopologicalSpace S] [TopologicalSpace P]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 3) P]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 3) ∞ P]
    [T2Space S] [T2Space P] [SecondCountableTopology S] [SecondCountableTopology P]
    [CompactSpace S] [CompactSpace P] [PathConnectedSpace S] [PathConnectedSpace P]
    [LocallyPathConnectedSpace S] {f : C(S,P)}
    {ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f} {Z : Set P} {v : S}
    {t : ℕ → FundamentalGroup P (f v)}
    {C : SubgroupCover (zero f v) (baseGroup (zero f) v)}
    {B : ℕ+ → Patch (zero f)}
    {disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P)}
    {sm : ∀ n, (B n).Smooth} {D : ℕ+ ↪ Coordinate (baseGroup (zero f) v)}


variable {W : Type} [TopologicalSpace W] [ChartedSpace (Euc 4) W] [T2Space W]
    [SecondCountableTopology W] [ConnectedSpace W] [IsManifold (𝓡 4) ∞ W]
    {k : ℕ} {R : Fin k → Type} [∀ r,TopologicalSpace (R r)] [∀ r,T2Space (R r)]
    {p : ∀ r,R r}
variable [∀ r,ConnectedSpace (R r)] [∀ r,ChartedSpace (Euc 4) (R r)]
    [∀ r,IsManifold (𝓡 4) ∞ (R r)] [∀ r,SecondCountableTopology (R r)]
    {T : ∀ r,Disks 4 Unit (R r)} {ψ : Fin k → Sum.Glue.Rim ≃ₜ Sum.Glue.Rim}

theorem successive_minimum (wit : SpatialWitness ef Z v t C B disj sm D)
    (os : OrientedAtlas 2 S) (o : InteriorOrientation (𝓡 4) W)
    (asph : HasContractibleCover (P × Ang))
    (sn : Subgroup.normalizer (baseGroup f v : Set _) = baseGroup f v)
    (pi : Function.Injective (FundamentalGroup.map f v)) {n : ℕ} (hn : 1 ≤ n)
    (gen : HasSurfaceGenus v n)
    (base : f v ∈ interior Z) (L J : Finset ℕ+)
    (p : ∀ r,R r) (smooth : ∀ r, DiskSmooth (𝓡 4) ((T r).e ()))
    (a b : C(S,W))
    (seq : SmoothSequence (S:=fun _ : Bool => S) (fun i x => if i then
      member B J disj sm (zero_embedding ef) x else member B L disj sm (zero_embedding ef) x)
      k R T ψ W (fun i x => if i then b x else a x)) :
    cW a b = ((L ∆ J).card : ℕ∞) ∧
    IsLeast (imageCounts a b) ((L ∆ J).card : ℕ∞) ∧
    (L ≠ J → ∀ ψ : S ≃ₜ S,
      (∀ A : Track a (b.comp (homeoMap ψ)), ¬ Function.Injective A.map) ∧
      (∀ A : Track (zeroSection (E:=ℝ) a) (zeroSection (E:=ℝ) (b.comp (homeoMap ψ))),
        ¬ Function.Injective A.map) ∧
      (∀ A : Track (zeroSection (E:=AddCircle (1:ℝ)) a)
        (zeroSection (E:=AddCircle (1:ℝ)) (b.comp (homeoMap ψ))), ¬ Function.Injective A.map)) ∧
    (∃ A : Track a b, Generic A ∧ (∀ z,(A.map z).2 = z.2) ∧
      (∀ r, IsImmersion (𝓡 2) (𝓡 4) ∞ (fun x => (A.map (x,r)).1)) ∧
      totalCrossings A = ((L ∆ J).card : ℕ∞)) ∧
    ∃ A : C(S × I,W × Euc 2), ContMDiff (cyl 2) planeModel ∞ A ∧
      (∀ᶠ r in 𝓝 (0:I), ∀ x, A (x,r) = (a x,0)) ∧
      (∀ᶠ r in 𝓝 (1:I), ∀ x, A (x,r) = (b x,0)) ∧
      ∀ r, IsSmoothEmbedding (𝓡 2) planeModel ∞ (fun x => A (x,r)) := by
  obtain ⟨cl,_,proper⟩ := sweep_proper base ef
  obtain ⟨sub,inside,whole⟩ := sweep_contains wit
  let ε := zero_embedding ef
  have contains (i : Bool) (x : S) :
      (if i then member B J disj sm ε x else member B L disj sm ε x) ∈ sweepSet f Z := by
    cases i
    · exact whole L x (member B L disj sm ε x).2
    · exact whole J x (member B J disj sm ε x).2
  obtain ⟨j,inj,loc,fix,Old,M,_,_,_,_,loops,_⟩ :=
    SmoothSequence.smooth_factor p seq smooth _ cl proper contains _ (sub (mem_range_self v))
  have left (x : S) : j (member B L disj sm ε x) = a x := fix false x
  have right (x : S) : j (member B J disj sm ε x) = b x := fix true x
  letI := euclidean (𝓡 4) W
  letI := manifold (𝓡 4) W
  obtain ⟨ii,ll⟩ := into_whole j _ inj loc
  let u := protectedMap (place ∘ j) _ ll (zero f) sub
  obtain ⟨eu,E,de,se,carry,mem,_⟩ :=
    protected_family (place ∘ j) _ ii ll B disj sm ε sub inside
  have away (n) : v ∉ (E n).active := by
    rw [(carry n).2.1]; exact wit.1 n
  obtain ⟨mi,le,nc⟩ := moved_minimum wit os o asph sn pi hn gen
    (place ∘ j) ii ll u eu (fun _ => rfl) M loops E de se away
    (fun n => (carry n).2.2) mem L J
  let i := SmoothInterior.inclusion (𝓡 4) W
  have eL : i.comp (member E L de se eu) = a :=
    ContinuousMap.ext fun x => (congrArg Subtype.val (mem L x)).trans (left x)
  have eJ : i.comp (member E J de se eu) = b :=
    ContinuousMap.ext fun x => (congrArg Subtype.val (mem J x)).trans (right x)
  refine ⟨?_,?_,?_,?_,protected_plane_maps j _ inj loc B disj sm ε sub inside L J left right⟩
  · rw [← eL,← eJ]; exact (whole_minimum _ _).trans mi
  · rw [← eL,← eJ]; exact (whole_least _ _ _).mpr le
  · rw [← eL,← eJ]
    exact fun h φ => (whole_nonconcordance _ _ φ).mpr (nc h φ)
  · obtain ⟨e,A,d,s,_,m,_⟩ := protected_family j _ inj loc B disj sm ε sub inside
    have eqL : member A L d s e = a := ContinuousMap.ext fun x => (m L x).trans (left x)
    have eqJ : member A J d s e = b := ContinuousMap.ext fun x => (m J x).trans (right x)
    rw [← eqL,← eqJ]
    exact ⟨track A L J d s e, generic A d L J s e, fun _ => rfl,
      regular A d L J s e, count A d L J s e⟩

end SurfaceConcordance.GraphBuild.Separation
