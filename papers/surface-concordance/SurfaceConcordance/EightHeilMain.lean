import SurfaceConcordance.SevenMain
import SurfaceConcordance.EightHeilLifts
import SurfaceConcordance.EightHeilBlock

/-! Corrected dependency path for SevenMain. See docs/HeilVIII.md. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology Geometric GraphBuild GraphBuild.Separation Band Manifold
open GraphBuild.Cyclic GraphBuild.Stabilize Exterior Sum.Glue
open scoped ContDiff Manifold
set_option maxHeartbeats 4200000
set_option linter.concreteInstances false
set_option warn.classDefReducibility false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold sphereAtlas sphereManifold

namespace GraphBuild.Stabilize
open Band.Family Filter
open scoped symmDiff
attribute [local instance] productAtlas productManifold

theorem theorem_1_2_checked (a b : Round) :
    CompactSpace N ∧ T2Space N ∧ PathConnectedSpace N ∧ SecondCountableTopology N ∧
    HasContractibleCover N ∧ HasCircleSplitting N ∧ HasContractibleCover (N × Cycle) ∧
    (∀ (x : N) (γ : FundamentalGroup N x) (k : ℕ), 0 < k → γ ^ k = 1 → γ = 1) ∧
    ∃ chN : ChartedSpace (Euc 3) N, letI := chN
      ∃ sm : IsManifold (𝓡 3) ∞ N, letI := sm
      ∃ sc : SecondCountableTopology N, letI := sc
        Nonempty (OrientedAtlas 3 N) ∧ PathConnectedSpace (LiftN × Cycle) ∧
        T2Space (LiftN × Cycle) ∧ SecondCountableTopology (LiftN × Cycle) ∧
        IsCoveringMap productProjection ∧ (∀ y, Nat.card (productProjection ⁻¹' {y}) = 2) ∧
        ∃ ch : ChartedSpace (Euc 4) (LiftN × Cycle), letI := ch
          IsManifold (𝓡 4) ∞ (LiftN × Cycle) ∧
          IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ productProjection ∧
          ∃ (o : OrientedAtlas 4 (N × Ang)) (p : OrientedAtlas 4 PairSpace)
              (D : Disks 4 Unit (N × Ang)) (T : Disks 4 Unit PairSpace),
              Positive o (D.e ()) ∧ Positive p (T.e ()) ∧ Nonempty (Extension D) ∧ Nonempty (Extension T) ∧
              (∀ z ∈ range (D.e ()), z.2 ∉ closedArc) ∧
              (∀ z ∈ range (T.e ()), z.1 ≠ a ∧ z.2 ≠ b) ∧
              ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (Euc 4) W),
                ∃ (_ : T2Space W) (_ : SecondCountableTopology W) (_ : CompactSpace W) (_ : ConnectedSpace W)
                  (_ : IsManifold (𝓡 4) ∞ W), Nonempty (OrientedAtlas 4 W) ∧
                ∃ (ψ : Sum.Glue.Rim ≃ₜ Sum.Glue.Rim) (G : Six.Step W D T ψ) (i : N × Ang → W) (j : PairSpace → W)
                  (g d : C(Round,W)),
                  FirstReflection ψ ∧ ExteriorMap D G.base i ∧ ExteriorMap T (G.limb ()) j ∧
                  SmoothClosedSide D G.base ∧ SmoothClosedSide T (G.limb ()) ∧
                  InjOn i (range (D.e ()))ᶜ ∧ InjOn j (range (T.e ()))ᶜ ∧
                  IsOpen (i '' (range (D.e ()))ᶜ) ∧ IsOpen (j '' (range (T.e ()))ᶜ) ∧
                  Disjoint (i '' (range (D.e ()))ᶜ) (j '' (range (T.e ()))ᶜ) ∧
                  (∀ z : N × Ang, z.2 ∈ short → z ∉ range (D.e ())) ∧
                  (∀ x, g x = j (a,x)) ∧ (∀ y, d y = j (y,b)) ∧
                  range g ∪ range d ⊆ j '' (range (T.e ()))ᶜ ∧
                  IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g ∧ IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d ∧
                  Framed d ∧ g b = d a ∧ (range g ∩ range d).Subsingleton ∧
                  NormalSurjective pairModel (𝓡 4) (g ∘ Prod.fst) (d ∘ Prod.snd) (b,a) ∧
                  ∃ (φ : FundamentalGroup (N × Ang) (baseN,0) ≃* FundamentalGroup W (i (baseN,0)))
                    (δ : FundamentalGroup W (i (baseN,0)) →* Six.Bit) (E : SubgroupCover (i (baseN,0)) δ.ker),
                    CarriesLoops i (univ ×ˢ short) φ.toMonoidHom ∧
                    δ.comp φ.toMonoidHom = Six.productBit ∧
                    (FundamentalGroup.mapOfEq E.projection E.over).range.comap φ.toMonoidHom =
                      (FundamentalGroup.mapOfEq productProjection
                        (rfl : productProjection fixedPoint = (baseN,0))).range ∧
                    (∀ y, Nat.card ((E.projection : E.Total → W) ⁻¹' {y}) = 2) ∧
                    T2Space E.Total ∧ SecondCountableTopology E.Total ∧
                    ∃ atlas : ChartedSpace (Euc 4) E.Total, letI := atlas
                      IsManifold (𝓡 4) ∞ E.Total ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ E.projection ∧
                      ∀ genus, 0 < genus → FamiliesAt E i g d a b genus := by
  obtain ⟨comp,haus,pc,count,asp,spl,yasp,tf,chN,sm,sc,ori,conn,t,scE,hp,two,ch,sE,dp,
    o,p,D,T,dp',tp,⟨eD⟩,⟨eT⟩,av,avoid,W,tw,cw,hw,sw,cpt,connW,mw,ow,
    ψ,G,i,j,g,d,reflected,l,r,leftGerm,rightGerm,ii,ij,oi,oj,apart,arc,gm,dm,hs,hg,hd,frame,meet,single,tr,
    φ,δ,E,loops,ext,im,twoE,hausE,countE,atlas,manE,proj,all⟩ :=
    one_graph_with_stabilized_lifts_checked a b
  letI := chN
  letI := sm
  letI := sc
  letI := ch
  letI := sE
  letI := scE
  letI := tw
  letI := cw
  letI := hw
  letI := sw
  letI := cpt
  letI := connW
  letI := mw
  letI := hausE
  letI := countE
  letI := atlas
  letI := manE
  refine ⟨comp,haus,pc,count,asp,spl,yasp,tf,chN,sm,sc,ori,conn,t,scE,hp,two,ch,sE,dp,
    o,p,D,T,dp',tp,⟨eD⟩,⟨eT⟩,av,avoid,W,tw,cw,hw,sw,cpt,connW,mw,ow,
    ψ,G,i,j,g,d,reflected,l,r,leftGerm,rightGerm,ii,ij,oi,oj,apart,arc,gm,dm,hs,hg,hd,frame,meet,single,tr,
    φ,δ,E,loops,ext,im,twoE,hausE,countE,atlas,manE,proj,?_⟩
  intro genus pos
  obtain ⟨S,top,lp,hausS,compS,pcS,scS,chS,smS,os,gen,f,ef,sep,pi,lift,v,Z,τ,χ,hz,base,
    det,ker,refl,C,B,disj,smooth,coords,wit,lifts,app,other⟩ := all genus pos
  letI := top
  letI := lp
  letI := hausS
  letI := compS
  letI := pcS
  letI := scS
  letI := chS
  letI := smS
  obtain ⟨oS⟩ := os
  obtain ⟨oX⟩ := ow
  have yp := original_persists wit oS yasp (pi v) pos (gen v) other.1 base
  have modified := Handle.modified_family E G eD eT l av hd oX oS yasp (pi v) pos (gen v)
    other.2.1 other.2.2.2.1 det ker refl wit app
  exact ⟨S,top,lp,hausS,compS,pcS,scS,chS,smS,⟨oS⟩,gen,f,ef,sep,pi,lift,v,Z,τ,χ,hz,base,
    det,ker,refl,C,B,disj,smooth,coords,wit,lifts,modified,yp,original_cover_persists det ker refl wit,other⟩

end GraphBuild.Stabilize
end SurfaceConcordance
