import SurfaceConcordance.SevenCoveredStabilized
import SurfaceConcordance.SevenInPlace
import SurfaceConcordance.SevenLiftsAll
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

def ModifiedFamily (i : N × Ang → W) (g d : C(Round,W)) (a b : Round) (f : C(S,N))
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
    Persists (fun L => member B' L disj' sm' eF) ∧
    CoverPersists v (fun L => member B' L disj' sm' eF) ∧
    (∀ L J, PairResult L J (member B' L disj' sm' eF) (member B' J disj' sm' eF)) ∧
    ∃ (U : Set W) (k : V → S),k 0 = s ∧ Function.Injective k ∧ Patch.Etale (n:=2) k ∧
      range k ⊆ O ∧ ∃ A : Strip old g U k (pole b),(F : S → W) = A.replace


variable {f : C(S,N)} {v : S} {χ : FundamentalGroup N (f v) →* DihedralGroup 0}
    {ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f} {Z : Set N}
    {t : ℕ → FundamentalGroup N (f v)}
    {C : SubgroupCover (zero f v) (baseGroup (zero f) v)} {B : ℕ+ → Patch (zero f)}
    {disj : Pairwise fun j k => Disjoint (range (B j).P) (range (B k).P)}
    {sm : ∀ j, (B j).Smooth} {D : ℕ+ ↪ Coordinate (baseGroup (zero f) v)}

theorem modified_family {D₀ : Disks 4 Unit (N × Ang)}
    {T : Disks 4 Unit PairSpace} {ψ : Rim4 ≃ₜ Rim4} {i : N × Ang → W}
    {g d : C(Round,W)} {a b : Round}
    (G : Six.Step W D₀ T ψ) (eD : Extension D₀) (eT : Extension T)
    (l : ExteriorMap D₀ G.base i) (av : ∀ z ∈ range (D₀.e ()), z.2 ∉ closedArc)
    (hd : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d)
    (o : OrientedAtlas 4 W) (os : OrientedAtlas 2 S) (asph : HasContractibleCover (N × Ang))
    (pi : Function.Injective (FundamentalGroup.map f v)) {n : ℕ} (hn : 1 ≤ n)
    (gen : HasSurfaceGenus v n)
    (pin : Function.Injective (surfaceHom (zero f) v (Path.refl _)))
    (bad : ¬ (baseGroup (zero f) v).Normal)
    (detect : DetectsAt (f v) χ) (ker : baseGroup f v ≤ χ.ker)
    (refl : ∀ n, χ (t n) = DihedralGroup.sr (n:=0) (-serial n : ℤ))
    (wit : SpatialWitness ef Z v t C B disj sm D)
    (app : AppliedWithLifts E i g d a b f ef v Z B disj sm) :
    ModifiedFamily E i g d a b f ef v Z B disj sm := by
  obtain ⟨old,s,p,O,R,F,eF,B',dj,m,eqo,eo,so,vr,op,opr,small,smallR,sep,near,outside,
    paths,eqπ,patches,mem,tr,away,va,lifts,all,strip⟩ := app
  obtain ⟨inj,proper,nn⟩ := old_group G eD eT l av f v old eqo pin bad
  have vs : v ∉ O := fun h => disjoint_left.mp sep h vr
  have stable := stabilized_persists G eD eT l av hd wit patches eqo vs small outside paths
    all os asph pi hn gen
  have covered := stabilized_cover_persists G eD eT l av hd detect ker refl wit eqo vs small
    paths patches eF dj m
  refine ⟨old,s,p,O,R,F,eF,B',dj,m,eqo,eo,so,vr,op,opr,small,smallR,sep,near,outside,
    paths,eqπ,patches,mem,tr,away,va,lifts,all,inj,proper,nn,?_,stable,covered,stable.in_place o,strip⟩
  obtain ⟨q,ec,sc,center,sub⟩ := disk_in_open v opr vr
  obtain ⟨_,_,_,_,_,_,_,_,_,pairs⟩ := wit
  let ε := zero_embedding ef
  have first (L J) (x) (hx : x ∈ R) (r : I) :=
    (pairs L J).2.2.2.1 x (interior_subset (smallR hx)) r
  have second (L J) (x) (hx : x ∈ R) (r : I) :
      (track B' L J dj m eF).map (x,r) = (i (f x,0),r) := by
    rw [(all.2.2.2.1 L J).2.2.2.1 x hx r,eqo]
  refine ⟨q,R,ec,sc,center,opr,sub,?_,fun L J x hx r => ⟨first L J x hx r,second L J x hx r⟩⟩
  intro L x hx
  exact ⟨congrArg Prod.fst (((track B L L disj sm ε).bottom.self_of_nhds x).symm.trans
      (first L L x hx 0)),
    congrArg Prod.fst (((track B' L L dj m eF).bottom.self_of_nhds x).symm.trans
      (second L L x hx 0))⟩

end Handle
end SurfaceConcordance

