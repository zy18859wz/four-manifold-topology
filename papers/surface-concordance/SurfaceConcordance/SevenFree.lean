import SurfaceConcordance.SevenMotion
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology SmoothInterior Manifold
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

variable {k : ℕ} {W Z Y : Type u} [TopologicalSpace W] [TopologicalSpace Z] [TopologicalSpace Y]
    {P : Fin (k+1) → Type u} [∀ i,TopologicalSpace (P i)]
    {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin (k+1) → Rim ≃ₜ Rim}
    {A : Disks 4 (Fin k) Z} {D : Disks 4 Unit W}
variable [T2Space Z] [ConnectedSpace Z] [CompactSpace Z] {K : Set Z}

theorem free_point (cl : IsClosed K) (ne : K.Nonempty) (proper : K ≠ univ)
    (off : ∀ z ∈ K, ∀ i x, A.e i x ≠ z) :
    ∃ z ∉ K, z ∉ ⋃ i,range (A.e i) := by
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have closed : IsClosed (⋃ i,range (A.e i)) :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (A.e i).continuous).isClosed
  by_contra! h
  have eq : K = (⋃ i,range (A.e i))ᶜ := by
    ext z
    constructor
    · intro hz he
      obtain ⟨i,x,hx⟩ := mem_iUnion.mp he
      exact off z hz i x hx
    · exact fun hz => by_contra (fun bad => hz (h z bad))
  exact proper (IsClopen.eq_univ ⟨cl,eq.symm ▸ closed.isOpen_compl⟩ ne)

theorem fresh_room (F : Old W A B φ) (cl : IsClosed K) (ne : K.Nonempty)
    (proper : K ≠ univ) (off : ∀ z ∈ K, ∀ i x, A.e i x ≠ z) :
    ∃ U : Set W, IsOpen U ∧ U ⊆ F.core ∧ U.Nonempty ∧
      ∀ z : A.remains, F.base z ∈ U → z.val ∉ K := by
  obtain ⟨z,hz,out⟩ := free_point cl ne proper off
  obtain ⟨x,hx⟩ : z ∈ range F.back := F.image.symm ▸ out
  let L := (Subtype.val : A.remains → Z) ⁻¹' K
  have closed : IsClosed (F.base '' L) :=
    F.left.isClosedMap _ (cl.preimage continuous_subtype_val)
  refine ⟨F.core \ F.base '' L,F.core_open.sdiff closed,sdiff_subset,
    ⟨x.val,x.property,?_⟩,fun y hy h => hy.2 ⟨y,h,rfl⟩⟩
  rintro ⟨y,hy,e⟩
  have same : y = F.oldPoint x := F.left.injective (e.trans (F.recover x).symm)
  exact hz ((congrArg Subtype.val same).trans hx ▸ (show y.val ∈ K from hy))

end SurfaceConcordance.Sum.Glue.Six
