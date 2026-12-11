import SurfaceConcordance.EightUniformFamily
import SurfaceConcordance.SevenMain

/-! Keep every clause of the stabilized family, adding the two relative
isotopy conclusions for the same common smooth disk and neighborhood. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology Geometric GraphBuild GraphBuild.Separation Band Manifold
open GraphBuild.Cyclic GraphBuild.Stabilize Exterior Sum.Glue Band.Family
open Sum.Glue.Six (Bit productBit)
open scoped ContDiff Manifold Classical
set_option maxHeartbeats 3600000
set_option linter.concreteInstances false
set_option warn.classDefReducibility false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold sphereAtlas sphereManifold
attribute [local instance] productAtlas productManifold

open Sum.Glue.Six.History
namespace Handle
open CircleCount
open scoped symmDiff
variable {S W : Type}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [PathConnectedSpace S] [LocallyPathConnectedSpace S]
  [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace W] [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
  [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]
  [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N] [SecondCountableTopology N]
  {w : W} {δ : FundamentalGroup W w →* Bit} (E : SubgroupCover w δ.ker)
  [ChartedSpace (Euc 4) E.Total]


def ModifiedUniform [ChartedSpace (Euc 4) (LiftN × Cycle)] (i : N × Ang → W) (g d : C(Round,W)) (a b : Round) (f : C(S,N))
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) (v : S) (Z : Set N)
    (B : ℕ+ → Patch (zero f))
    (disj : Pairwise fun n m => Disjoint (range (B n).P) (range (B m).P))
    (sm : ∀ n,(B n).Smooth) : Prop :=
  let ε := zero_embedding ef
  ∃ (old : C(S,W)) (s : S) (p : Path v s) (O R : Set S)
    (F : C(S,W)) (eF : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F)
    (B' : ℕ+ → Patch F)
    (disj' : Pairwise fun l k => Disjoint (range (B' l).P) (range (B' k).P))
    (sm' : ∀ n,(B' n).Smooth),
    (∀ y,old y = i (f y,0)) ∧ IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ old ∧
    s ∈ O ∧ v ∈ R ∧ IsOpen O ∧ IsOpen R ∧ O ⊆ f ⁻¹' interior Z ∧
    R ⊆ f ⁻¹' interior Z ∧ Disjoint O R ∧ (∀ r,f (p r) ∈ interior Z) ∧
    (∀ x,x ∉ O → F x = old x) ∧
    (∀ x y : S,x ∉ O → y ∉ O → ∀ h : Path x y,∃ k : Path x y,
      h.Homotopic k ∧ ∀ u,F (k u) = old (k u)) ∧
    (∀ e : F v = old v,FundamentalGroup.mapOfEq F e = FundamentalGroup.map old v) ∧
    (∀ n,(B' n).j = (B n).j ∧ (B' n).active = (B n).active ∧
      ∀ z,(B' n).P z = i ((B n).P z)) ∧
    (∀ L x,F x = old x → member B' L disj' sm' eF x = i (member B L disj sm ε x)) ∧
    (∀ L K z,F z.1 = old z.1 →
      (track B' L K disj' sm' eF).map z = Prod.map i id ((track B L K disj sm ε).map z)) ∧
    (∀ L K z,F z.1 ≠ old z.1 →
      (track B' L K disj' sm' eF).map z = (F z.1,z.2) ∧
      Prod.map i id ((track B L K disj sm ε).map z) = (old z.1,z.2)) ∧
    (∀ n,v ∉ (B' n).active) ∧ CompatibleLifts E eF B' disj' sm' v ∧
    FamilyConclusion B' disj' sm' eF old d v s a p R ∧
    Function.Injective (FundamentalGroup.map old v) ∧
    (FundamentalGroup.map old v).range ≠ ⊤ ∧ ¬ (FundamentalGroup.map old v).range.Normal ∧
    CommonDisk v f i (fun L => member B L disj sm ε) (fun L => member B' L disj' sm' eF)
      (fun L J => track B L J disj sm ε) (fun L J => track B' L J disj' sm' eF) ∧
    (∃ (q : C(UnitDisk 2,S)) (V : Set S), IsClosedEmbedding q ∧ DiskSmooth (𝓡 2) q ∧
      q (origin 2) = v ∧ IsOpen V ∧ range q ⊆ V ∧
      (∀ L x, x ∈ V → member B L disj sm ε x = (f x,0) ∧
        member B' L disj' sm' eF x = i (f x,0)) ∧
      (∀ L J x, x ∈ V → ∀ r,draw B L J (x,r) = (f x,0) ∧
        draw B' L J (x,r) = i (f x,0)) ∧
      Coherent productProjection v V (fun L => member B L disj sm ε) ∧
      Coherent E.projection v V (fun L => member B' L disj' sm' eF)) ∧
    Persists (fun L => member B' L disj' sm' eF) ∧
    CoverPersists v (fun L => member B' L disj' sm' eF) ∧
    (∀ L J, PairResult L J (member B' L disj' sm' eF) (member B' J disj' sm' eF)) ∧
    ∃ (U : Set W) (k : V → S),k 0 = s ∧ Function.Injective k ∧ Patch.Etale (n:=2) k ∧
      range k ⊆ O ∧ ∃ A : Strip old g U k (pole b),(F : S → W) = A.replace



variable [ChartedSpace (Euc 4) (LiftN × Cycle)] [IsManifold (𝓡 4) ∞ (LiftN × Cycle)]
    [SecondCountableTopology (LiftN × Cycle)] [T2Space (LiftN × Cycle)]
    [IsManifold (𝓡 4) ∞ E.Total] [T2Space E.Total] [SecondCountableTopology E.Total]
    {f : C(S,N)} {v : S} {χ : FundamentalGroup N (f v) →* DihedralGroup 0}
    {ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f} {Z : Set N}
    {B : ℕ+ → Patch (zero f)}
    {disj : Pairwise fun j k => Disjoint (range (B j).P) (range (B k).P)}
    {sm : ∀ j, (B j).Smooth}

theorem modified_uniform {i : N × Ang → W} {g d : C(Round,W)} {a b : Round}
    (two : ∀ y, Nat.card (productProjection ⁻¹' {y}) = 2)
    (dp : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ productProjection)
    (twoE : ∀ y, Nat.card ((E.projection : E.Total → W) ⁻¹' {y}) = 2)
    (proj : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ E.projection)
    (lift : FixedLifts ef v B disj sm χ)
    (app : ModifiedFamily E i g d a b f ef v Z B disj sm) :
    ModifiedUniform E i g d a b f ef v Z B disj sm := by
  obtain ⟨old,s,p,O,R,F,eF,B',dj,m,eqo,eo,so,vr,op,opr,small,smallR,sep,near,outside,
    paths,eqπ,patches,mem,tr,away,va,lifts,all,inj,proper,nn,disk,rest⟩ := app
  refine ⟨old,s,p,O,R,F,eF,B',dj,m,eqo,eo,so,vr,op,opr,small,smallR,sep,near,outside,
    paths,eqπ,patches,mem,tr,away,va,lifts,all,inj,proper,nn,disk,?_,rest⟩
  obtain ⟨q,V,eq,sq,center,vo,sub,fixed,traces⟩ := disk
  have hv : v ∈ V := sub ⟨_,center⟩
  have fix (L J) (x) (hx : x ∈ V) (t : I) :
      draw B L J (x,t) = (f x,0) ∧ draw B' L J (x,t) = i (f x,0) :=
    ⟨congrArg Prod.fst (traces L J x hx t).1,congrArg Prod.fst (traces L J x hx t).2⟩
  refine ⟨q,V,eq,sq,center,vo,sub,fixed,fix,?_,?_⟩
  · obtain ⟨_,U,_,pr,_,_,iso⟩ := lift
    apply coherent product_cover two dp hv _ U pr
    intro L J
    obtain ⟨A,over,start,finish,smooth,emb⟩ := iso L J
    refine ⟨A,start,finish,?_,smooth,emb⟩
    intro x hx t
    have eq (r : I) : productProjection (A (x,r)) = (f x,0) :=
      (over _).trans (fix L J x hx r).1
    exact (product_cover.const_of_comp (A.continuous.comp (continuous_const.prodMk continuous_id))
      (fun a b => (eq a).trans (eq b).symm) t 0).trans (start x)
  · obtain ⟨_,U,pr,_,_,_,iso⟩ := lifts
    apply coherent E.covering twoE proj hv _ U pr
    intro L J
    obtain ⟨A,over,start,finish,smooth,emb⟩ := iso L J
    refine ⟨A,start,finish,?_,smooth,emb⟩
    intro x hx t
    have eq (r : I) : E.projection (A (x,r)) = i (f x,0) :=
      (over _).trans (fix L J x hx r).2
    exact (E.covering.const_of_comp (A.continuous.comp (continuous_const.prodMk continuous_id))
      (fun a b => (eq a).trans (eq b).symm) t 0).trans (start x)

end Handle
end SurfaceConcordance
