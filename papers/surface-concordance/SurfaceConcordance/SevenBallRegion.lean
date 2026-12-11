import SurfaceConcordance.SevenBallCarry
import SurfaceConcordance.GlueDim

/-! A compact set protecting every original patch and its access paths, the whole stabilized surface, and the full dual, with room left on the original side. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Set Filter Topology Geometric Manifold Exterior Sum.Glue
open scoped Manifold ContDiff
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold

open Band Separation
attribute [local instance] productAtlas productManifold

variable {P W S : Type} [TopologicalSpace P] [ChartedSpace (Euc 3) P]
    [T2Space P] [ConnectedSpace P] [CompactSpace P]
    [TopologicalSpace W] [ChartedSpace (Euc 4) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
    [TopologicalSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    {D : Disks 4 Unit (P × Ang)} {T : Disks 4 Unit PairSpace} {ψ : Rim4 ≃ₜ Rim4}
    {i : P × Ang → W}

theorem protected_sets (G : Six.Step W D T ψ) (l : ExteriorMap D G.base i)
    (av : ∀ z ∈ range (D.e ()), z.2 ∉ closedArc)
    (F : C(S,W)) (eF : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F)
    (d : C(Round,W)) (ed : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d) :
    ∃ (K : Set (P × Ang)) (L : Set W), IsClosed K ∧ K ⊆ (range (D.e ()))ᶜ ∧
      (univ ×ˢ short) ⊆ K ∧ IsCompact L ∧ i '' K ⊆ L ∧ range F ⊆ L ∧ range d ⊆ L ∧
      ∃ z, z ∉ range (D.e ()) ∧ i z ∉ L := by
  let K : Set (P × Ang) := Prod.snd ⁻¹' closedArc
  have cl : IsClosed K := arc_closed.preimage continuous_snd
  have off : K ⊆ (range (D.e ()))ᶜ := fun z hz h => av z h hz
  have short_in : (univ ×ˢ short) ⊆ K := fun _ h => arc_contains h.2
  have ci : ContinuousOn i K := fun z hz =>
    (l z (off hz)).2.contMDiffAt.continuousAt.continuousWithinAt
  have ck := cl.isCompact.image_of_continuousOn ci
  have cf := isCompact_range F.continuous
  have cd := isCompact_range d.continuous
  let L := i '' K ∪ range F ∪ range d
  refine ⟨K,L,cl,off,short_in,(ck.union cf).union cd,
    subset_union_left.trans subset_union_left,subset_union_right.trans subset_union_left,
    subset_union_right,?_⟩
  letI : CompactSpace Disk4 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have closed := (isCompact_range (D.e ()).continuous).isClosed
  let U := (range (D.e ()))ᶜ \ K
  have ou : IsOpen U := closed.isOpen_compl.sdiff cl
  have sub : U ⊆ (range (D.e ()))ᶜ := sdiff_subset
  have ne : U.Nonempty := by
    obtain ⟨p⟩ := (inferInstance : Nonempty P)
    by_contra h
    have eq : K = (range (D.e ()))ᶜ := Subset.antisymm off
      (fun z hz => by_contra fun bad => h ⟨z,hz,bad⟩)
    have op : IsOpen K := eq.symm ▸ closed.isOpen_compl
    have all : K = univ := IsClopen.eq_univ ⟨cl,op⟩ ⟨(p,0),arc_contains short_arc.2.1⟩
    exact half_off (show (p,half) ∈ K from all.symm ▸ mem_univ _)
  have ov := l.open_image ou sub
  have first := lower_dimensional_image (𝓡 2) (n:=4) (by simp [Euc]) F
    (eF.contMDiff.mdifferentiable (by simp)) _ ov (ne.image i)
  obtain ⟨_,⟨⟨z,hz,rfl⟩,hf⟩,hd⟩ := lower_dimensional_image (𝓡 2) (n:=4)
    (by simp [Euc]) d (ed.contMDiff.mdifferentiable (by simp)) _ (ov.sdiff cf.isClosed) first
  refine ⟨z,hz.1,?_⟩
  rintro ((⟨t,ht,e⟩|h)|h)
  · exact hz.2 ((l.inj G.left.injective (off ht) hz.1 e) ▸ ht)
  · exact hf h
  · exact hd h
end SurfaceConcordance.GraphBuild.Stabilize
