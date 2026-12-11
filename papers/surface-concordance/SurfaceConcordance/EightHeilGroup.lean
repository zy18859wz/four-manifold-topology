import SurfaceConcordance.SevenRotateGroup
import SurfaceConcordance.EightHeil

/-! Corrected dependency path for SevenRotateGroup. See docs/HeilVIII.md. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation.Rotate
open Band Band.Family Set Topology Geometric Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S P : Type} [TopologicalSpace S] [TopologicalSpace P]
    {f : C(S,P)} {v : S}

variable [ChartedSpace (Euc 2) S] [T2Space S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    [ChartedSpace (Euc 3) P]
attribute [local instance] productAtlas

variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 3) ∞ P]
    [T2Space P] [SecondCountableTopology S] [SecondCountableTopology P]
    [CompactSpace S] [CompactSpace P] [PathConnectedSpace P]

omit [LocallyPathConnectedSpace S] in
theorem spatial_normalizer_checked (os : OrientedAtlas 2 S) (op : OrientedAtlas 3 P)
    (asph : HasContractibleCover P) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (nonsep : IsPathConnected (range f)ᶜ) (v : S)
    {n : ℕ} (hn : 1 ≤ n) (genus : HasSurfaceGenus v n)
    (pi : Function.Injective (FundamentalGroup.map f v))
    (t : FundamentalGroup P (f v)) (outside : t ∉ baseGroup f v) (sq : t ^ 2 ∈ baseGroup f v) :
    Subgroup.normalizer (baseGroup f v : Set _) = baseGroup f v := by
  have h : surfaceHom f v (Path.refl (f v)) = FundamentalGroup.map f v := MonoidHom.ext (bare f v)
  exact surface_normalizer_checked os op asph f ef nonsep.isConnected v (Path.refl (f v)) hn genus
    (by rw [h]; exact pi) t outside sq

end SurfaceConcordance.GraphBuild.Separation.Rotate
