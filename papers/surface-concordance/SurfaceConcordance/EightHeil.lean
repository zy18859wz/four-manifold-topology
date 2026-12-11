import SurfaceConcordance.Heil

/-! Corrected dependency path for Heil. See docs/HeilVIII.md. -/
noncomputable section
namespace SurfaceConcordance
open Manifold Set Topology CircleCount Geometric SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Heil (1981), Theorem (1), closed nonseparating specialization.
All topological and smooth hypotheses are bound in the declaration. -/
axiom External.heil_closed_nonseparating {S P : Type*}
    [TopologicalSpace S] [TopologicalSpace P]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 3) P]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 3) ∞ P]
    [T2Space S] [T2Space P] [CompactSpace S] [CompactSpace P]
    [SecondCountableTopology S] [SecondCountableTopology P]
    [PathConnectedSpace S] [PathConnectedSpace P]
    (os : OrientedAtlas 2 S) (op : OrientedAtlas 3 P)
    (asph : HasContractibleCover P) (f : C(S,P)) (emb : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (nonsep : IsConnected (range f)ᶜ) (v : S) {z : P} (a : Path z (f v))
    {g : ℕ} (hg : 1 ≤ g) (genus : HasSurfaceGenus v g)
    (inj : Function.Injective (surfaceHom f v a))
    (larger : Subgroup.normalizer (surfaceImage f v a : Set (FundamentalGroup P z)) ≠
      surfaceImage f v a) :
    ∃ p : C(P,AddCircle (1 : ℝ)), CircleFibre f p v

section
variable {S P : Type*} [TopologicalSpace S] [TopologicalSpace P]

variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 3) P]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 3) ∞ P]
    [T2Space S] [T2Space P] [CompactSpace S] [CompactSpace P]
    [SecondCountableTopology S] [SecondCountableTopology P]
    [PathConnectedSpace S] [PathConnectedSpace P]
    (os : OrientedAtlas 2 S) (op : OrientedAtlas 3 P) (asph : HasContractibleCover P)
    (f : C(S,P)) (emb : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (nonsep : IsConnected (range f)ᶜ) (v : S) {z : P} (a : Path z (f v))
    {g : ℕ} (hg : 1 ≤ g) (genus : HasSurfaceGenus v g)
    (inj : Function.Injective (surfaceHom f v a))

include os op asph emb nonsep hg genus inj in
theorem Geometric.surface_normalizer_checked (t : FundamentalGroup P z)
    (outside : t ∉ surfaceImage f v a) (sq : t ^ 2 ∈ surfaceImage f v a) :
    Subgroup.normalizer (surfaceImage f v a : Set (FundamentalGroup P z)) =
      surfaceImage f v a := by
  by_contra ne
  obtain ⟨p,hp⟩ := External.heil_closed_nonseparating os op asph f emb nonsep v a hg genus inj ne
  obtain ⟨χ,hχ⟩ := External.circle_fibre_kernel f emb.isEmbedding p v hp a
  rw [← hχ,MonoidHom.mem_ker,map_pow,pow_two] at sq
  have zero := congrArg Multiplicative.toAdd sq
  change (χ t).toAdd + (χ t).toAdd = 0 at zero
  apply outside
  rw [← hχ,MonoidHom.mem_ker]
  apply Multiplicative.toAdd.injective
  change (χ t).toAdd = 0
  omega

end
end SurfaceConcordance
