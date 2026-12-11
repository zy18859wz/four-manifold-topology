import SurfaceConcordance.EightHeilMain
import SurfaceConcordance.EightUniformData

/-! Full graph-manifold theorem with the uniform extension of both
fixed covers and the explicit disk-relative lifting assertions. -/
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
open Band.Family Filter Sum.Glue.Six.History
open scoped symmDiff
attribute [local instance] productAtlas productManifold

def UniformFamiliesAt [ChartedSpace (Euc 4) (LiftN × Cycle)] [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N]
    [SecondCountableTopology N] {W : Type} [TopologicalSpace W] [ChartedSpace (Euc 4) W]
    [IsManifold (𝓡 4) ∞ W] [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
    {w : W} {δ : FundamentalGroup W w →* Six.Bit} (E : SubgroupCover w δ.ker)
    [ChartedSpace (Euc 4) E.Total]
    (i : N × Ang → W) (G d : C(Round,W)) (a b : Round) (g : ℕ) : Prop :=
    ∃ S : Type, ∃ t : TopologicalSpace S, letI := t
      ∃ lp : LocallyPathConnectedSpace S, letI := lp
      ∃ haus : T2Space S, letI := haus
      ∃ comp : CompactSpace S, letI := comp
      ∃ pc : PathConnectedSpace S, letI := pc
      ∃ sc : SecondCountableTopology S, letI := sc
      ∃ chS : ChartedSpace (Euc 2) S, letI := chS
      ∃ sm : IsManifold (𝓡 2) ∞ S, letI := sm
      Nonempty (OrientedAtlas 2 S) ∧
      (∀ z : S, HasSurfaceGenus z g) ∧
      ∃ (f : C(S,N)) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f), IsPathConnected (range f)ᶜ ∧
        (∀ z, Function.Injective (FundamentalGroup.map f z)) ∧
        (∃ l : C(S,LiftN), IsClosedEmbedding l ∧ (∀ z, projection (l z) = f z) ∧
          projection ⁻¹' range f = range l ∪ range (invol.comp l) ∧
          Disjoint (range l) (range (invol.comp l))) ∧
        ∃ (s : S) (Z : Set N) (t : ℕ → FundamentalGroup N (f s))
          (χ : FundamentalGroup N (f s) →* DihedralGroup 0),
          IsClosed Z ∧ f s ∈ interior Z ∧ DetectsAt (f s) χ ∧ baseGroup f s ≤ χ.ker ∧
          (∀ n, χ (t n) = DihedralGroup.sr (n:=0) (-serial n : ℤ)) ∧
          ∃ (C : SubgroupCover (zero f s) (baseGroup (zero f) s))
            (B : ℕ+ → Patch (zero f))
            (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
            (sm : ∀ j, (B j).Smooth)
            (D : ℕ+ ↪ Coordinate (baseGroup (zero f) s)),
          SpatialWitness ef Z s t C B disj sm D ∧ FixedLifts ef s B disj sm χ ∧
          Handle.ModifiedUniform E i G d a b f ef s Z B disj sm ∧
          let ε := zero_embedding ef
          let F := fun L => member B L disj sm ε
          Persists F ∧ CoverPersists s F ∧
          Subgroup.normalizer (baseGroup f s : Set _) = baseGroup f s ∧
          Function.Injective (surfaceHom (zero f) s (Path.refl (zero f s))) ∧
          baseGroup (zero f) s ≠ ⊤ ∧ ¬ (baseGroup (zero f) s).Normal ∧
          (∀ L, Function.Injective (FundamentalGroup.map (F L) s) ∧
            ∃ a : Path (zero f s) (F L s), (∀ r, a r = zero f s) ∧
              surfaceHom (F L) s a = surfaceHom (zero f) s (Path.refl (zero f s))) ∧
          ∀ L R : Finset ℕ+,
            cW (F L) (F R) = ((L ∆ R).card : ℕ∞) ∧
            IsLeast (imageCounts (F L) (F R)) ((L ∆ R).card : ℕ∞) ∧
            (L ≠ R → ∀ φ : S ≃ₜ S,
              (∀ A : Track (F L) ((F R).comp (homeoMap φ)), ¬ Function.Injective A.map) ∧
              (∀ A : Track (zeroSection (E:=ℝ) (F L)) (zeroSection (E:=ℝ) ((F R).comp (homeoMap φ))),
                ¬ Function.Injective A.map) ∧
              (∀ A : Track (zeroSection (E:=AddCircle (1:ℝ)) (F L))
                  (zeroSection (E:=AddCircle (1:ℝ)) ((F R).comp (homeoMap φ))),
                ¬ Function.Injective A.map)) ∧
            ∃ U : C(S × I,(N × Ang) × Euc 2), ContMDiff (cyl 2) planeModel ∞ U ∧
              (∀ᶠ r in 𝓝 (0:I), ∀ x, U (x,r) = (F L x,0)) ∧
              (∀ᶠ r in 𝓝 (1:I), ∀ x, U (x,r) = (F R x,0)) ∧
              ∀ r, IsSmoothEmbedding (𝓡 2) planeModel ∞ (fun x => U (x,r))

theorem theorem_1_2_uniform (a b : Round) :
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
                      AllHistories productProjection ∧ AllHistories E.projection ∧
                      ∀ genus, 0 < genus → UniformFamiliesAt E i g d a b genus := by
  obtain ⟨comp,haus,pc,count,asp,spl,yasp,tf,chN,sm,sc,ori,conn,t,scE,hp,two,ch,sE,dp,
    o,p,D,T,dp',tp,⟨eD⟩,⟨eT⟩,av,avoid,W,tw,cw,hw,sw,cpt,connW,mw,ow,
    ψ,G,i,j,g,d,reflected,l,r,leftGerm,rightGerm,ii,ij,oi,oj,apart,arc,gm,dm,hs,hg,hd,frame,meet,single,tr,
    φ,δ,E,loops,ext,im,twoE,hausE,countE,atlas,manE,proj,all⟩ :=
    theorem_1_2_checked a b
  letI := chN
  letI := sm
  letI := sc
  letI := ch
  letI := sE
  letI := scE
  letI := t
  letI := conn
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
    φ,δ,E,loops,ext,im,twoE,hausE,countE,atlas,manE,proj,
    all_histories hp two dp,all_histories E.covering twoE proj,?_⟩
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
  exact ⟨S,top,lp,hausS,compS,pcS,scS,chS,smS,os,gen,f,ef,sep,pi,lift,v,Z,τ,χ,hz,base,
    det,ker,refl,C,B,disj,smooth,coords,wit,lifts,
    Handle.modified_uniform E two dp twoE proj lifts app,other⟩

end GraphBuild.Stabilize
end SurfaceConcordance
