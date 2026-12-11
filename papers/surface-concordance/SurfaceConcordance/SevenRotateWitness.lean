import SurfaceConcordance.SevenRotateGroup
import SurfaceConcordance.SevenFamily
import SurfaceConcordance.PlaneIsotopy

/-! Apply the actual image comparison to a single spatial witness. Even
the square-root witness for Heil's argument follows from the labels. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation.Rotate
open Band Band.Family Set Topology Geometric Manifold Filter
open scoped Manifold ContDiff symmDiff
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S P : Type} [TopologicalSpace S] [TopologicalSpace P]
    {f : C(S,P)} {v : S}

/-- A nonidentity self-dual horizontal label supplies a representative
in the first factor with square in the spatial subgroup. -/
theorem spatial_root (a : FundamentalGroup P (f v)) (d : Coordinate (baseGroup (zero f) v))
    (eq : d.val = label _ (up f v a)) :
    ∃ t : FundamentalGroup P (f v), t ∉ baseGroup f v ∧ t ^ 2 ∈ baseGroup f v := by
  have outside : a ∉ baseGroup f v := by
    rintro ⟨k,rfl⟩
    apply d.property.2
    rw [eq,label_identity_iff]
    refine ⟨k,?_⟩
    rw [bare,bare]
    exact Qiao.map_comp f (zeroIn P) v k
  have dual : reverseLabel (baseGroup f v) (label _ a) = label _ a := by
    rw [reverseLabel_mk]
    apply up_reflect f v
    rw [map_inv,← reverseLabel_mk,← eq]
    exact d.property.1
  obtain ⟨t,ht,sq⟩ := (selfDual_iff_exists_square_mem _ _).mp dual
  exact ⟨t,fun hm => outside ((label_identity_iff _ _).mp
    (ht.symm.trans ((label_identity_iff _ _).mpr hm))),sq⟩

attribute [local instance] productAtlas productManifold
variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 3) P]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 3) ∞ P]
    [T2Space S] [T2Space P] [SecondCountableTopology S] [SecondCountableTopology P]
    [CompactSpace S] [CompactSpace P] [PathConnectedSpace S] [PathConnectedSpace P]
    [LocallyPathConnectedSpace S]
    {ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f} {Z : Set P}
    {t : ℕ → FundamentalGroup P (f v)}
    {C : SubgroupCover (zero f v) (baseGroup (zero f) v)}
    {B : ℕ+ → Patch (zero f)}
    {disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P)}
    {sm : ∀ n, (B n).Smooth} {D : ℕ+ ↪ Coordinate (baseGroup (zero f) v)}

end SurfaceConcordance.GraphBuild.Separation.Rotate
