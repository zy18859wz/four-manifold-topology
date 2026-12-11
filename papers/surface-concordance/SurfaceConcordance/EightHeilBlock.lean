import SurfaceConcordance.BlockAll
import SurfaceConcordance.EightHeilStraighten

/-! Corrected dependency path for BlockAll. See docs/HeilVIII.md. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology Geometric GraphBuild GraphBuild.Separation Band Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold

namespace GraphBuild.Cyclic

theorem smooth_surfaces_checked [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N]
    [SecondCountableTopology N] (onN : OrientedAtlas 3 N) (g : ℕ) (hg : 0 < g) :
    ∃ S : Type, ∃ t : TopologicalSpace S, letI := t
      T2Space S ∧ CompactSpace S ∧ PathConnectedSpace S ∧ SecondCountableTopology S ∧
      ∃ chS : ChartedSpace (Euc 2) S, letI := chS
      IsManifold (𝓡 2) ∞ S ∧ Nonempty (OrientedAtlas 2 S) ∧
      (∀ z : S, HasSurfaceGenus z g) ∧
      ∃ f : C(S,N), IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f ∧ IsPathConnected (range f)ᶜ ∧
        (∀ z, Function.Injective (FundamentalGroup.map f z)) ∧
        (∃ l : C(S,LiftN), IsClosedEmbedding l ∧ (∀ z, projection (l z) = f z) ∧
          projection ⁻¹' range f = range l ∪ range (invol.comp l) ∧
          Disjoint (range l) (range (invol.comp l))) ∧
        ∃ (s : S) (Z : Set N) (c : C(Cycle,S)) (b : ℕ → Cylinder → N)
          (t : ℕ → FundamentalGroup N (f s)) (χ : FundamentalGroup N (f s) →* DihedralGroup 0),
          IsClosed Z ∧ f s ∈ interior Z ∧ IsSmoothEmbedding 𝓘(ℝ,ℝ) (𝓡 2) ∞ c ∧
          Subgroup.normalizer (baseGroup f s : Set (FundamentalGroup N (f s))) = baseGroup f s ∧
          (∀ k : ℤ, (FundamentalGroup.map c 0 (FundamentalGroup.fromPath ⟦loopOnce⟧)) ^ k = 1 →
            k = 0) ∧
          (∀ n, Disjoint (b n '' strip) Z) ∧
          (∀ n, ContinuousOn (b n) strip) ∧
          (∀ n, ∀ x ∈ strip, ∀ y ∈ strip, b n x = b n y ↔ y = x ∨ y = twist x) ∧
          (∀ n, ∀ x ∈ strip, b n x ∈ range f ↔ x.2 = -1 ∨ x.2 = 1) ∧
          (∀ n, b n '' strip ∩ range f = range (f.comp c)) ∧
          (∀ n, Separation.basedCore (b n) f s (t n)) ∧
          baseGroup f s ≤ χ.ker ∧
          (∀ n, χ (t n) = DihedralGroup.sr (n:=0) (-serial n : ℤ)) ∧
          (∀ n, t n ^ 2 ∈ baseGroup f s) ∧
          (∀ n, t n ∉ baseGroup f s) ∧
          Function.Injective (fun n => label (baseGroup f s) (t n)) := by
  obtain ⟨S,top,haus,comp,pc,ori,gen,f,ef,col,conn,inj,lift,s,Z,c,b,t,χ,hz,base,ec,ess,
    dis,cont,fib,seam,rim,core,ker,refl,sq,out,dist⟩ := strip_surfaces g hg
  letI := top
  letI := haus
  letI := comp
  letI := pc
  haveI : SecondCountableTopology S := ori.1
  obtain ⟨ch,sm,⟨os⟩,curve⟩ := External.atlas_along_circle ori c ec
  letI := ch
  letI := sm
  obtain ⟨h,H,_,emb⟩ := External.smooth_bicollar f ef col
  have sep := carry_nonsep h conn
  have sp := carry_split h H ef lift
  obtain ⟨pi,χ',closed,base',_,ess',dis',cont',fib',seam',rim',core',ker',refl',sq',out',dist'⟩ :=
    move_data h f s Z c b t χ inj hz base ec ess dis cont fib seam rim core ker refl sq out dist
  have norm := normal_at_surface_checked os onN emb sep hg (gen s) (pi s) _ (sq' 0) (out' 0)
  exact ⟨S,top,haus,comp,pc,ori.1,ch,sm,⟨os⟩,gen,(homeoMap h).comp f,emb,sep,pi,sp,
    s,h '' Z,c,fun n => h ∘ b n,fun n => FundamentalGroup.map (homeoMap h) (f s) (t n),χ',
    closed,base',curve,norm,ess',dis',cont',fib',seam',rim',core',ker',refl',sq',out',dist'⟩

theorem fixed_manifold_checked :
    CompactSpace N ∧ T2Space N ∧ PathConnectedSpace N ∧ SecondCountableTopology N ∧
    HasContractibleCover N ∧ HasCircleSplitting N ∧
    (∀ (x : N) (γ : FundamentalGroup N x) (k : ℕ), 0 < k → γ ^ k = 1 → γ = 1) ∧
    ∃ chN : ChartedSpace (Euc 3) N, letI := chN
      IsManifold (𝓡 3) ∞ N ∧ Nonempty (OrientedAtlas 3 N) ∧
      ∀ (g : ℕ), 0 < g →
    ∃ S : Type, ∃ t : TopologicalSpace S, letI := t
      T2Space S ∧ CompactSpace S ∧ PathConnectedSpace S ∧ SecondCountableTopology S ∧
      ∃ chS : ChartedSpace (Euc 2) S, letI := chS
      IsManifold (𝓡 2) ∞ S ∧ Nonempty (OrientedAtlas 2 S) ∧
      (∀ z : S, HasSurfaceGenus z g) ∧
      ∃ f : C(S,N), IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f ∧ IsPathConnected (range f)ᶜ ∧
        (∀ z, Function.Injective (FundamentalGroup.map f z)) ∧
        (∃ l : C(S,LiftN), IsClosedEmbedding l ∧ (∀ z, projection (l z) = f z) ∧
          projection ⁻¹' range f = range l ∪ range (invol.comp l) ∧
          Disjoint (range l) (range (invol.comp l))) ∧
        ∃ (s : S) (Z : Set N) (c : C(Cycle,S)) (b : ℕ → Cylinder → N)
          (t : ℕ → FundamentalGroup N (f s)) (χ : FundamentalGroup N (f s) →* DihedralGroup 0),
          IsClosed Z ∧ f s ∈ interior Z ∧ IsSmoothEmbedding 𝓘(ℝ,ℝ) (𝓡 2) ∞ c ∧
          Subgroup.normalizer (baseGroup f s : Set (FundamentalGroup N (f s))) = baseGroup f s ∧
          (∀ k : ℤ, (FundamentalGroup.map c 0 (FundamentalGroup.fromPath ⟦loopOnce⟧)) ^ k = 1 →
            k = 0) ∧
          (∀ n, Disjoint (b n '' strip) Z) ∧
          (∀ n, ContinuousOn (b n) strip) ∧
          (∀ n, ∀ x ∈ strip, ∀ y ∈ strip, b n x = b n y ↔ y = x ∨ y = twist x) ∧
          (∀ n, ∀ x ∈ strip, b n x ∈ range f ↔ x.2 = -1 ∨ x.2 = 1) ∧
          (∀ n, b n '' strip ∩ range f = range (f.comp c)) ∧
          (∀ n, Separation.basedCore (b n) f s (t n)) ∧
          baseGroup f s ≤ χ.ker ∧
          (∀ n, χ (t n) = DihedralGroup.sr (n:=0) (-serial n : ℤ)) ∧
          (∀ n, t n ^ 2 ∈ baseGroup f s) ∧
          (∀ n, t n ∉ baseGroup f s) ∧
          Function.Injective (fun n => label (baseGroup f s) (t n)) := by
  obtain ⟨count,ch,sm,⟨o⟩⟩ := double_oriented
  letI := count
  letI := ch
  letI := sm
  exact ⟨inferInstance,inferInstance,inferInstance,count,double_aspherical,circle_splitting,
    double_torsion_free,ch,sm,⟨o⟩,smooth_surfaces_checked o⟩

end GraphBuild.Cyclic
end SurfaceConcordance
