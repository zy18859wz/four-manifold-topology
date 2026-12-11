import SurfaceConcordance.EightPair
import SurfaceConcordance.EightDiskExample
import SurfaceConcordance.EightInterior
noncomputable section
namespace SurfaceConcordance.CompactExample
open Set Filter Topology Geometric Manifold Exterior Sum.Glue Sum.Glue.Six SmoothInterior
open Band Band.Family GraphBuild.Stabilize Handle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold round_connected
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
set_option Elab.async false

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [ChartedSpace (EuclideanHalfSpace 4) Z] [IsManifold (𝓡∂ 4) ∞ Z] [ConnectedSpace Z] [CompactSpace Z]
local notation "Z₀" => space (𝓡∂ 4) Z
local notation "ιZ" => SmoothInterior.inclusion (𝓡∂ 4) Z
local instance compactchartsZ : ChartedSpace (Euc 4) Z₀ := euclidean (𝓡∂ 4) Z
local instance compactsmoothZ : IsManifold (𝓡 4) ∞ Z₀ := manifold (𝓡∂ 4) Z
local instance compactconnZ : ConnectedSpace Z₀ := interiorConnected (𝓡∂ 4)

open DiskBundle GraphBuild.Separation
variable {Y : Type} [TopologicalSpace Y] {π : C(S,Y)} (D : Double π)

def Stabilized (Z : Type) [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [CompactSpace Z] [ConnectedSpace Z] [ChartedSpace (EuclideanHalfSpace 4) Z]
    [IsManifold (𝓡∂ 4) ∞ Z] (π : C(S,Y)) (χ : ∀ p,FundamentalGroup Y (π p) →* Bit)
    (a c : Round) : Prop :=
  letI := euclidean (𝓡∂ 4) Z
  ∃ (o : InteriorOrientation (𝓡∂ 4) Z) (p : OrientedAtlas 4 PairSpace)
    (L : Disks 4 Unit (space (𝓡∂ 4) Z)) (T : Disks 4 Unit PairSpace),
    Positive o (L.e ()) ∧ Positive p (T.e ()) ∧
    (∀ z ∈ range (T.e ()), z.1 ≠ a ∧ z.2 ≠ c) ∧
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : T2Space W) (_ : SecondCountableTopology W) (_ : CompactSpace W) (_ : ConnectedSpace W)
      (_ : IsManifold (𝓡∂ 4) ∞ W),
      Attached (Z:=Z) W L T ∧ Pair (W:=W) π χ a

theorem stabilize (o : InteriorOrientation (𝓡∂ 4) Z) (bd : ((𝓡∂ 4).boundary Z).Nonempty)
    (asp : HasContractibleCover Z) (os : OrientedAtlas 2 S)
    {n : ℕ} (hn : 1 ≤ n) (gen : ∀ v : S,HasSurfaceGenus v n)
    (ρ : C(Z,D.Total)) (data : D.Ready (ρ.comp (ιZ))) (a c : Round) :
    Stabilized Z π D.character a c := by
  obtain ⟨f,ef,_,h,idx,B,A,p,v,u,t,ca,ins,hp,hv,_,ad,core,nt,_⟩ := data
  obtain ⟨pr⟩ := sphere_product
  obtain ⟨J,L,op,lc,mem,la,pl,⟨eL⟩,left,off⟩ := left_disk ef o ca p hp
  obtain ⟨T,pt,_,_,avoid,⟨eT⟩⟩ := factor_ball pr a c
  obtain ⟨W,tw,cw,haus,count,compact,connected,sw,att⟩ :=
    External.boundary_reflected_sum (Z:=Z) bd o pr L T pl pt
  letI := tw
  letI := cw
  letI := haus
  letI := count
  letI := compact
  letI := connected
  letI := sw
  refine ⟨o,pr,L,T,pl,pt,avoid,W,tw,cw,haus,count,compact,connected,sw,att,?_⟩
  obtain ⟨_,_,ψ,G,i,j,_,l,r,_⟩ := att
  obtain ⟨bij,inj,ker,_,index,_⟩ := idx p
  have pin : Function.Injective (surfaceHom f v (Path.refl _)) := by
    rw [map_at_refl]; exact (idx v).2.1
  unfold surfaceImage at ker index
  rw [map_at_refl] at ker index
  exact pair_of_step (W:=W) (interior_contractible_cover (𝓡∂ 4) asp) os hn
    (gen v) pin ad core nt π D.character p _ bij inj (project_comp _ _ h p) ker index
    ef ca ins hp hv op lc mem la G eL eT l r left off avoid

end SurfaceConcordance.CompactExample
