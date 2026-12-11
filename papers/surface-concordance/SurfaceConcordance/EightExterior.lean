import SurfaceConcordance.EightTube
noncomputable section
namespace SurfaceConcordance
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

variable {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [ConnectedSpace W] [CompactSpace W]
local notation "W₀" => space (𝓡∂ 4) W
local notation "ιW" => SmoothInterior.inclusion (𝓡∂ 4) W
local instance exteriorchartsW : ChartedSpace (Euc 4) W₀ := euclidean (𝓡∂ 4) W
local instance exteriorsmoothW : IsManifold (𝓡 4) ∞ W₀ := manifold (𝓡∂ 4) W
local instance exteriorconnW : ConnectedSpace W₀ := interiorConnected (𝓡∂ 4)

namespace CompactExample
/-- Remove exactly the open tube in the interior. The full exterior still
contains every point of the boundary of the original manifold. -/
abbrev FullOutside (U : Set W₀) : Set W := ((ιW) '' U)ᶜ

theorem outside_mem (U : Set W₀) (x : ↥(Uᶜ)) : x.val.val ∈ FullOutside (W:=W) U := by
  rintro ⟨y,h,e⟩
  have hy : y = x.val := Subtype.ext e
  exact x.property (hy ▸ h)

def addBoundary (U : Set W₀) : C(↥(Uᶜ),FullOutside (W:=W) U) :=
  ⟨fun x => ⟨x.val.val,outside_mem (W:=W) U x⟩,
    continuous_subtype_val.subtype_val.subtype_mk _⟩
end CompactExample
open CompactExample

/-- Collar theorem, Lee 2e 9.25–9.26. Shrink the collar off K, move
its zero level a positive distance inward and fix the complement. This
restricts to both complements for every subset of K. -/
axiom External.collar_complement_equivalence (U K : Set W₀) (c : IsCompact K) (sub : U ⊆ K) :
    IsEquivalence (addBoundary (W:=W) U)

namespace CompactExample
def ExteriorIso (f : C(S,W₀)) : Prop :=
  Nonempty (Tube f) ∧ ∀ (T : Tube f),
    let A := FullOutside (W:=W) (interior T.body)
    PathConnectedSpace A ∧ ∀ y : A,Function.Bijective (FundamentalGroup.map (Sum.inclusion A) y)

theorem full_exterior {f : C(S,W₀)} (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (f : S → W₀))
    {d : C(Round,W₀)} (ed : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (d : Round → W₀))
    {s : S} {a : Round} (dual : DualPoint f d s a) :
    ExteriorIso (W:=W) f := by
  obtain ⟨tubes,bij⟩ := exterior_inclusion f ef d ed s a dual.1 dual.2.1 dual.2.2
  refine ⟨tubes,fun T => ?_⟩
  let A := FullOutside (W:=W) (interior T.body)
  let j := addBoundary (W:=W) (interior T.body)
  let l := Sum.inclusion (Outside T.body)
  let r := Sum.inclusion A
  have ej : IsEquivalence j :=
    External.collar_complement_equivalence (W:=W) _ _ (tube_compact T) interior_subset
  letI := outside_connected f ef T
  have con : PathConnectedSpace A := by
    obtain ⟨g,⟨h⟩,⟨k⟩⟩ := ej
    exact IsEquivalence.connected (i:=g) ⟨j,⟨k⟩,⟨h⟩⟩
  letI := con
  obtain ⟨x⟩ := (inferInstance : Nonempty (Outside T.body))
  refine ⟨con,fun y => move_basepoint r (j x) y (PathConnectedSpace.somePath _ _) ?_⟩
  have hj := Interior.map_bijective j ej x
  have hi := Interior.map_bijective (ιW) (interiorEquivalence (W:=W) (𝓡∂ 4)) (l x)
  have eq : FundamentalGroup.map r (j x) ∘ FundamentalGroup.map j x =
      FundamentalGroup.map (ιW) (l x) ∘ FundamentalGroup.map l x :=
    funext fun z => (Qiao.map_comp j r x z).symm.trans (Qiao.map_comp l (ιW) x z)
  have hb : Function.Bijective (FundamentalGroup.map r (j x) ∘ FundamentalGroup.map j x) :=
    eq.symm ▸ hi.comp (bij T x)
  exact ⟨fun u v h => by
    obtain ⟨u,rfl⟩ := hj.2 u
    obtain ⟨v,rfl⟩ := hj.2 v
    exact congrArg _ (hb.1 h),fun z => by
    obtain ⟨y,hy⟩ := hb.2 z
    exact ⟨_,hy⟩⟩
end CompactExample
end SurfaceConcordance
