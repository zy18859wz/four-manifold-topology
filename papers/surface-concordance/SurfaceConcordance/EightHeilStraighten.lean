import SurfaceConcordance.BlockStraighten
import SurfaceConcordance.EightHeil

/-! Corrected dependency path for BlockStraighten. See docs/HeilVIII.md. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology Geometric GraphBuild GraphBuild.Separation Band Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold

namespace GraphBuild.Cyclic
open CategoryTheory
variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [SecondCountableTopology S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    [ch : ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N] [SecondCountableTopology N]
    {f : C(S,N)} {s : S} {g : ℕ}

theorem normal_at_surface_checked (os : OrientedAtlas 2 S) (onN : OrientedAtlas 3 N)
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) (conn : IsPathConnected (range f)ᶜ)
    (hg : 0 < g) (gen : HasSurfaceGenus s g) (inj : Function.Injective (FundamentalGroup.map f s))
    (t : FundamentalGroup N (f s)) (sq : t^2 ∈ baseGroup f s) (out : t ∉ baseGroup f s) :
    Subgroup.normalizer (baseGroup f s : Set (FundamentalGroup N (f s))) = baseGroup f s := by
  have pi : Function.Injective (surfaceHom f s (Path.refl (f s))) := by
    intro a b e
    rw [bare,bare] at e
    exact inj e
  exact surface_normalizer_checked os onN double_aspherical f ef conn.isConnected s
    (Path.refl (f s)) hg gen pi t out sq

end GraphBuild.Cyclic
end SurfaceConcordance
