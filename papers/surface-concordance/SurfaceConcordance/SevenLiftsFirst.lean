import SurfaceConcordance.SevenLiftsFamily
import SurfaceConcordance.SevenBallAll
import SurfaceConcordance.SevenBallCarry

/-! The same connected smooth cover of the stabilized manifold, fixed
before any choice of surface, lifted member or pair of indices. -/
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

namespace GraphBuild.Stabilize
variable [ChartedSpace (Euc 3) N] {W : Type} [TopologicalSpace W] [T2Space W]
    [SecondCountableTopology W] [ConnectedSpace W] [ChartedSpace (Euc 4) W]
    [IsManifold (𝓡 4) ∞ W] {D : Disks 4 Unit (N × Ang)}
    {T : Disks 4 Unit PairSpace} {ψ : Rim4 ≃ₜ Rim4} {i : N × Ang → W}

theorem first_cover (G : Six.Step W D T ψ) (eD : Extension D) (eT : Extension T)
    (l : ExteriorMap D G.base i) (arc : ∀ z : N × Ang, z.2 ∈ short → z ∉ range (D.e ())) :
    ∃ (φ : FundamentalGroup (N × Ang) (baseN,0) ≃* FundamentalGroup W (i (baseN,0)))
       (δ : FundamentalGroup W (i (baseN,0)) →* Bit) (E : SubgroupCover (i (baseN,0)) δ.ker),
      CarriesLoops i (univ ×ˢ short) φ.toMonoidHom ∧
      δ.comp φ.toMonoidHom = productBit ∧
      (FundamentalGroup.mapOfEq E.projection E.over).range.comap φ.toMonoidHom =
        (FundamentalGroup.mapOfEq productProjection
          (rfl : productProjection fixedPoint = (baseN,0))).range ∧
      (∀ y, Nat.card ((E.projection : E.Total → W) ⁻¹' {y}) = 2) ∧
      T2Space E.Total ∧ SecondCountableTopology E.Total ∧
      ∃ ch : ChartedSpace (Euc 4) E.Total, letI := ch
        IsManifold (𝓡 4) ∞ E.Total ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ E.projection := by
  obtain ⟨φ,loops⟩ := old_loop_iso G eD eT l (univ ×ˢ short)
    (fun z hz => arc z hz.2) (x:=(baseN,0)) ⟨mem_univ _,short_arc.2.1⟩ rfl
  let δ := productBit.comp φ.symm.toMonoidHom
  have ext : δ.comp φ.toMonoidHom = productBit := MonoidHom.ext fun x =>
    congrArg productBit (φ.symm_apply_apply x)
  have onto : Function.Surjective δ := Six.product_onto.comp φ.symm.surjective
  obtain ⟨E⟩ := chart_subgroupCover (𝓡 4) _ δ.ker
  refine ⟨φ,δ,E,loops,ext,?_,Six.smooth_double δ onto E⟩
  rw [E.image_eq,product_character]
  ext z
  change δ (φ z) = 1 ↔ productBit z = 1
  rw [show δ (φ z) = productBit z from DFunLike.congr_fun ext z]
end GraphBuild.Stabilize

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

def AppliedWithLifts (i : N × Ang → W) (g d : C(Round,W)) (a b : Round) (f : C(S,N))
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
    ∃ (U : Set W) (k : V → S),k 0 = s ∧ Function.Injective k ∧ Patch.Etale (n:=2) k ∧
      range k ⊆ O ∧ ∃ A : Strip old g U k (pole b),(F : S → W) = A.replace


variable {f : C(S,N)} {v : S} {χ : FundamentalGroup N (f v) →* DihedralGroup 0}
    {ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f} {Z : Set N}
    {t : ℕ → FundamentalGroup N (f v)}
    {C : SubgroupCover (zero f v) (baseGroup (zero f) v)} {B : ℕ+ → Patch (zero f)}
    {disj : Pairwise fun j k => Disjoint (range (B j).P) (range (B k).P)}
    {sm : ∀ j, (B j).Smooth} {D : ℕ+ ↪ Coordinate (baseGroup (zero f) v)}

omit [T2Space W] [SecondCountableTopology W] [ConnectedSpace W] in
theorem applied_with_lifts [IsManifold (𝓡 4) ∞ E.Total]
    [SecondCountableTopology E.Total] [T2Space E.Total]
    (dp : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ E.projection)
    {i : N × Ang → W} (base : i (baseN,0) = w)
    (cont : ∀ z ∈ (univ : Set N) ×ˢ short, ContinuousAt i z)
    (φ : FundamentalGroup (N × Ang) (baseN,0) →* FundamentalGroup W w)
    (loops : CarriesLoops i (univ ×ˢ short) φ) (ext : δ.comp φ = productBit)
    (detect : DetectsAt (f v) χ) (ker : baseGroup f v ≤ χ.ker)
    (refl : ∀ n, χ (t n) = DihedralGroup.sr (n:=0) (-serial n : ℤ))
    (data : SpatialWitness ef Z v t C B disj sm D)
    {g d : C(Round,W)} {a b : Round} (app : Applied i g d a b f ef v Z B disj sm) :
    AppliedWithLifts E i g d a b f ef v Z B disj sm := by
  obtain ⟨old,s,p,O,R,F,eF,T,dt,mt,eo,emb,so,vr,oo,orr,os,rs,apart,path,out,paths,pi,
    eqs,mem,tracks,moved,all,formula⟩ := app
  have hv : v ∉ O := disjoint_right.mp apart vr
  have away n : Disjoint (range (B n).j) O :=
    disjoint_left.mpr fun _ hx h => (data.2.1 n (inP B hx)).1 (interior_subset (os h))
  have acc : AccessOff (zero f) F i v O := by
    intro z hz η
    obtain ⟨q,hq,h⟩ := paths v z hv hz η
    exact ⟨q,hq,fun r => ((h r).trans (eo _)).symm⟩
  have lft := stabilized_lifts detect ker refl data i (univ ×ˢ short) (Subset.refl _)
    cont base φ loops δ ext E dp eF T dt mt O hv away acc (fun n => (eqs n).2.2)
  refine ⟨old,s,p,O,R,F,eF,T,dt,mt,eo,emb,so,vr,oo,orr,os,rs,apart,path,out,paths,pi,
    eqs,mem,tracks,moved,?_,lft,all,formula⟩
  intro n
  rw [(eqs n).2.1]
  exact data.1 n
end Handle

end SurfaceConcordance
