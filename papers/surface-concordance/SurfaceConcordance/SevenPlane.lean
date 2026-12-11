import SurfaceConcordance.SevenPatchFamily
import SurfaceConcordance.SevenInterior
import SurfaceConcordance.PlaneIsotopy

/-! Smooth isotopies in the product with a plane for the actual
members, including their pointwise images in an ambient connected sum. -/
noncomputable section
namespace SurfaceConcordance.Band.Family
open Set Filter Topology Geometric Manifold SmoothInterior Sum.Glue.Six
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X W : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace W]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W] [T2Space W]
    [SecondCountableTopology W]

section
variable {u : C(S,W)} (B : ℕ+ → Patch u)
    (disj : Pairwise fun i k => Disjoint (range (B i).P) (range (B k).P))
    (sm : ∀ n, (B n).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ u)

/-- Start with the actual regular homotopy for the pair. -/
theorem member_plane (L R : Finset ℕ+) :
    ∃ A : C(S × I,W × Euc 2), ContMDiff (cyl 2) planeModel ∞ A ∧
      (∀ᶠ r in 𝓝 (0:I), ∀ x, A (x,r) = (member B L disj sm ef x,0)) ∧
      (∀ᶠ r in 𝓝 (1:I), ∀ x, A (x,r) = (member B R disj sm ef x,0)) ∧
      ∀ r, IsSmoothEmbedding (𝓡 2) planeModel ∞ (fun x => A (x,r)) :=
  plane_isotopy (member_embedding B disj L sm ef) (member_embedding B disj R sm ef)
    (track B L R disj sm ef)
end

section
variable {f : C(S,X)} [ChartedSpace (Euc 4) X] (j : X → W) (K : Set X) (inj : InjOn j K)
    (loc : ∀ x ∈ K, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x)
    (B : ℕ+ → Patch f)
    (disj : Pairwise fun i k => Disjoint (range (B i).P) (range (B k).P))
    (sm : ∀ n, (B n).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (sub : range f ⊆ K) (inside : ∀ n, range (B n).P ⊆ K)

include inj loc sub inside in
theorem protected_plane (L R : Finset ℕ+) :
    ∃ A : C(S × I,W × Euc 2), ContMDiff (cyl 2) planeModel ∞ A ∧
      (∀ᶠ r in 𝓝 (0:I), ∀ x, A (x,r) = (j (member B L disj sm ef x),0)) ∧
      (∀ᶠ r in 𝓝 (1:I), ∀ x, A (x,r) = (j (member B R disj sm ef x),0)) ∧
      ∀ r, IsSmoothEmbedding (𝓡 2) planeModel ∞ (fun x => A (x,r)) := by
  obtain ⟨e,T,d,m,_,eq,_⟩ := protected_family j K inj loc B disj sm ef sub inside
  obtain ⟨A,sa,bot,top,emb⟩ := member_plane T d m e L R
  exact ⟨A,sa,bot.mono (fun _ h x => (h x).trans (Prod.ext (eq L x) rfl)),
    top.mono (fun _ h x => (h x).trans (Prod.ext (eq R x) rfl)),emb⟩

include inj loc sub inside in
theorem protected_plane_maps (L R : Finset ℕ+) {g h : C(S,W)}
    (gl : ∀ x, j (member B L disj sm ef x) = g x)
    (hr : ∀ x, j (member B R disj sm ef x) = h x) :
    ∃ A : C(S × I,W × Euc 2), ContMDiff (cyl 2) planeModel ∞ A ∧
      (∀ᶠ r in 𝓝 (0:I), ∀ x, A (x,r) = (g x,0)) ∧
      (∀ᶠ r in 𝓝 (1:I), ∀ x, A (x,r) = (h x,0)) ∧
      ∀ r, IsSmoothEmbedding (𝓡 2) planeModel ∞ (fun x => A (x,r)) := by
  obtain ⟨A,sa,bot,top,emb⟩ := protected_plane j K inj loc B disj sm ef sub inside L R
  exact ⟨A,sa,bot.mono (fun _ hh x => (hh x).trans (Prod.ext (gl x) rfl)),
    top.mono (fun _ hh x => (hh x).trans (Prod.ext (hr x) rfl)),emb⟩
end

theorem interior_member_plane {f : C(S,space (𝓡 4) W)}
    (B : ℕ+ → Patch f)
    (disj : Pairwise fun i k => Disjoint (range (B i).P) (range (B k).P)) :
    letI := euclidean (𝓡 4) W
    ∀ (sm : ∀ n, (B n).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
      (L R : Finset ℕ+),
    ∃ A : C(S × I,W × Euc 2), ContMDiff (cyl 2) planeModel ∞ A ∧
      (∀ᶠ r in 𝓝 (0:I), ∀ x, A (x,r) = ((member B L disj sm ef x).val,0)) ∧
      (∀ᶠ r in 𝓝 (1:I), ∀ x, A (x,r) = ((member B R disj sm ef x).val,0)) ∧
      ∀ r, IsSmoothEmbedding (𝓡 2) planeModel ∞ (fun x => A (x,r)) := by
  letI := euclidean (𝓡 4) W
  intro sm ef L R
  exact protected_plane (SmoothInterior.inclusion (𝓡 4) W) univ
    (fun _ _ _ _ e => Subtype.val_injective e)
    (fun z _ => (fullInterior W).symm.isLocalDiffeomorph z) B disj sm ef
    (subset_univ _) (fun _ => subset_univ _) L R

end SurfaceConcordance.Band.Family
