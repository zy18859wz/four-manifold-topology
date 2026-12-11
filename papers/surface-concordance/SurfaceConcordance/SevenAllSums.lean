import SurfaceConcordance.SevenRegion
import SurfaceConcordance.SevenOrientation
import SurfaceConcordance.SevenStabMinimum
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Separation Exterior
open SmoothInterior CircleCount
open Band Band.Family Filter Topology Set Geometric Manifold Sum.Glue Sum.Glue.Six
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold angularAtlas angularManifold productAtlas productManifold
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

theorem original_persists (wit : SpatialWitness ef Z v t C B disj sm D)
    (os : OrientedAtlas 2 S) (asph : HasContractibleCover (P × Ang))
    (pi : Function.Injective (FundamentalGroup.map f v)) {n : ℕ} (hn : 1 ≤ n)
    (gen : HasSurfaceGenus v n)
    (sn : Subgroup.normalizer (baseGroup f v : Set _) = baseGroup f v)
    (base : f v ∈ interior Z) :
    Persists (fun L => member B L disj sm (zero_embedding ef)) := by
  intro L J k R top haus conn atlas mani sc T ψ smooth W tw cw hw scw con mw orient a b seq
  obtain ⟨o⟩ := interior_orientation orient
  let p := fun r => Classical.choice (inferInstance : Nonempty (R r))
  exact successive_minimum wit os o asph sn pi hn gen base L J p smooth a b seq

variable {X : Type} [TopologicalSpace X] [ChartedSpace (Euc 4) X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [IsManifold (𝓡 4) ∞ X]
    {A : P × Ang → X} {δ : Disks 4 Unit (P × Ang)} {τ : Disks 4 Unit PairSpace}
    {rimMap : Rim4 ≃ₜ Rim4} {d : C(Round,X)} {y : Round}
    {old F : C(S,X)} {eF : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F}
    {E : ℕ+ → Patch F} {de : Pairwise fun l k => Disjoint (range (E l).P) (range (E k).P)}
    {se : ∀ n,(E n).Smooth}
    {s : S} {O U : Set S} {path : Path v s}

theorem stabilized_persists
    (G : Step X δ τ rimMap) (eδ : Extension δ) (eτ : Extension τ)
    (l : ExteriorMap δ G.base A) (av : ∀ z ∈ range (δ.e ()), z.2 ∉ closedArc)
    (hd : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d)
    (wit : SpatialWitness ef Z v t C B disj sm D)
    (patches : ∀ n,(E n).j = (B n).j ∧ (E n).active = (B n).active ∧
      ∀ z,(E n).P z = A ((B n).P z))
    (eqo : ∀ z,old z = A (f z,0)) (vs : v ∉ O)
    (small : O ⊆ f ⁻¹' interior Z) (outside : ∀ z, z ∉ O → F z = old z)
    (paths : ∀ x y : S,x ∉ O → y ∉ O → ∀ h : Path x y,∃ k : Path x y,
      h.Homotopic k ∧ ∀ r,F (k r) = old (k r))
    (all : Handle.FamilyConclusion E de se eF old d v s y path U)
    (os : OrientedAtlas 2 S) (asph : HasContractibleCover (P × Ang))
    (pi : Function.Injective (FundamentalGroup.map f v)) {n : ℕ} (hn : 1 ≤ n)
    (gen : HasSurfaceGenus v n)
    : Persists (fun L => member E L de se eF) := by
  intro L J k R top haus conn atlas mani sc T ψ smooth W tw cw hw scw con mw orient a b seq
  obtain ⟨o⟩ := interior_orientation orient
  let p := fun r => Classical.choice (inferInstance : Nonempty (R r))
  obtain ⟨K,V,j,off,wide,sub,fv,inside,dv,ret,left,right⟩ :=
    stabilized_region G eδ eτ l av hd wit patches eF de se L J p smooth a b seq
  have ca (z) (hz : z ∈ K) := (l z (off hz)).2.contMDiffAt.continuousAt
  have ci : ContinuousOn A K := fun z hz => (ca z hz).continuousWithinAt
  have base : j (A (zero f v)) = j (F v) := congrArg j ((eqo v).symm.trans (outside v vs).symm)
  obtain ⟨m,H,Old,M,loops⟩ := ret.factor sub ci (wide ⟨mem_univ _,short_arc.2.1⟩) base
  have inj := ret.1
  have loc := ret.2.1
  letI := euclidean (𝓡 4) W
  letI := manifold (𝓡 4) W
  obtain ⟨ii,ll⟩ := into_whole j _ inj loc
  let u := protectedMap (place ∘ j) _ ll F fv
  obtain ⟨eu,E',de',se',carry,mem,tr⟩ :=
    protected_family (place ∘ j) _ ii ll E de se eF fv inside
  obtain ⟨mi,le,nc⟩ := Handle.stabilized_minimum wit os o asph pi hn gen A eqo vs small paths
    (fun r x hx => ca x (wide ⟨mem_univ _,(wit.2.1 r hx).2⟩)) patches all hd
    (place ∘ j) V ii ll fv inside dv u eu (fun _ => rfl) wide M loops
    E' de' se' carry mem tr L J
  let i := SmoothInterior.inclusion (𝓡 4) W
  have eL : i.comp (member E' L de' se' eu) = a :=
    ContinuousMap.ext fun x => (congrArg Subtype.val (mem L x)).trans (left x)
  have eJ : i.comp (member E' J de' se' eu) = b :=
    ContinuousMap.ext fun x => (congrArg Subtype.val (mem J x)).trans (right x)
  refine ⟨?_,?_,?_,?_,protected_plane_maps j _ inj loc E de se eF fv inside L J left right⟩
  · rw [← eL,← eJ]; exact (whole_minimum _ _).trans mi
  · rw [← eL,← eJ]; exact (whole_least _ _ _).mpr le
  · rw [← eL,← eJ]
    exact fun h φ => (whole_nonconcordance _ _ φ).mpr (nc h φ)
  · obtain ⟨e,A,d,s,_,m,_⟩ := protected_family j _ inj loc E de se eF fv inside
    have eqL : member A L d s e = a := ContinuousMap.ext fun x => (m L x).trans (left x)
    have eqJ : member A J d s e = b := ContinuousMap.ext fun x => (m J x).trans (right x)
    rw [← eqL,← eqJ]
    exact ⟨track A L J d s e, generic A d L J s e, fun _ => rfl,
      regular A d L J s e, count A d L J s e⟩


end SurfaceConcordance.GraphBuild.Stabilize

