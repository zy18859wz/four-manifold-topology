import SurfaceConcordance.SevenPair
import SurfaceConcordance.SevenFactor
import SurfaceConcordance.SevenFurther
import SurfaceConcordance.SevenBallRegion
import SurfaceConcordance.SevenBallAll
import SurfaceConcordance.SevenBallGroup
import SurfaceConcordance.SevenStab
import SurfaceConcordance.SevenStabDual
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

/-- All image tracks enter the minimum. The last two conjuncts give a regular
representative attaining it and a smooth collared isotopy one plane higher. -/
def PairResult (L J : Finset ℕ+) (a b : C(S,W)) : Prop :=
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
      ∀ r, IsSmoothEmbedding (𝓡 2) planeModel ∞ (fun x => A (x,r))

variable {X : Type} [TopologicalSpace X] [ChartedSpace (Euc 4) X]

/-- The endpoints and all attaching choices are universally quantified.
The sequence remembers the actual parametrized old exteriors and the
new ambient maps. There is no condition on the summands' torsion. -/
def Persists (M : Finset ℕ+ → C(S,X)) : Prop :=
  ∀ (L J : Finset ℕ+) (k : ℕ) (R : Fin k → Type)
    [t : ∀ r,TopologicalSpace (R r)] [h : ∀ r,T2Space (R r)]
    [co : ∀ r,ConnectedSpace (R r)] [ch : ∀ r,ChartedSpace (Euc 4) (R r)]
    [mf : ∀ r,IsManifold (𝓡 4) ∞ (R r)] [sc : ∀ r,SecondCountableTopology (R r)]
    (T : ∀ r, Disks 4 Unit (R r)) (ψ : Fin k → Sum.Glue.Rim ≃ₜ Sum.Glue.Rim),
    (∀ r, DiskSmooth (𝓡 4) ((T r).e ())) →
    ∀ (W : Type) [tw : TopologicalSpace W] [cw : ChartedSpace (Euc 4) W]
      [hw : T2Space W] [scw : SecondCountableTopology W]
      [con : ConnectedSpace W] [mw : IsManifold (𝓡 4) ∞ W],
      OrientedAtlas 4 W → ∀ (a b : C(S,W)),
      SmoothSequence (S:=fun _ : Bool => S) (fun i x => if i then M J x else M L x)
        k R T ψ W (fun i x => if i then b x else a x) → PairResult L J a b

end SurfaceConcordance.GraphBuild.Stabilize

