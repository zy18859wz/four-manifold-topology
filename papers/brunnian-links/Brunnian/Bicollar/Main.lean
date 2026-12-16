module

public import Brunnian.Bicollar.Neighborhood
public import Brunnian.Background.DiskComplement

/-!
# Cutting along an embedded spanning system

The simply connected missing-disk region follows from the ball
complement calculation. The disjoint strips come from the explicit
flat-disk construction in stereographic coordinates.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Topology Filter

variable {ι : Type} [Finite ι]

theorem Bicollar.separate {K : ι → Region} (h : ∀ i, IsClosed (K i))
    (d : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ U : ι → Region, (∀ i, IsOpen (U i) ∧ K i ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  have e : Pairwise fun i j => Disjoint (𝓝ˢ (K i)) (𝓝ˢ (K j)) :=
    fun i j ne => disjoint_nhdsSet_nhdsSet (h i) (h j) (d ne)
  exact Pairwise.exists_mem_filter_basis_of_disjoint (l := fun i => 𝓝ˢ (K i)) e
    (fun i => hasBasis_nhdsSet (K i))

namespace Bing

theorem disjoint_strips (D : Brunnian.Disks.Parametrized) (X : Four)
    (b : ι → V → V) (F : ι → V → ℝ) (hx : X.pts = sphere 4 \ ⋃ i, b i '' sphere 2)
    (hb : ∀ i, IsEmb (b i) (disk 3) (sphere 4))
    (hd : Pairwise (fun i j => Disjoint (b i '' disk 3) (b j '' disk 3)))
    (hF : ∀ i, Coorients (F i) (b i '' disk 3)) :
    ∃ N, Bicollars X (fun i => b i '' disk 3) F N := by
  obtain ⟨U,o,d⟩ := Bicollar.separate
    (fun i => ((compact_disk 3).image_of_continuousOn (hb i).smooth.continuousOn).isClosed) hd
  choose W h using fun i => Bicollar.neighborhood D (hb i) (hF i) (o i).1 (o i).2
  have s : X.pts ⊆ sphere 4 := hx.le.trans sdiff_subset
  have sub (i) : W i ⊆ X.pts := by
    obtain ⟨_,_,e⟩ := (h i).opened
    intro x a
    apply hx.ge
    refine ⟨(e.le a).1,?_⟩
    intro q
    obtain ⟨j,g⟩ := mem_iUnion.mp q
    by_cases k : i = j
    · subst j
      exact disjoint_left.mp (h i).rim a g
    exact disjoint_left.mp (d k) ((h i).sub a) ((o j).2 (image_mono (sphere_disk_subset 2) g))
  let N (i) : Set X.pts := Subtype.val ⁻¹' W i
  refine ⟨N,fun i => ?_,fun i x xh => ?_,?_,fun i => ?_,fun i => ?_,fun i => ?_,?_⟩
  · obtain ⟨V',v,e⟩ := (h i).opened
    have eq : N i = Subtype.val ⁻¹' V' := by
      ext x
      exact ⟨fun a => (e.le a).2,fun a => e.ge ⟨s x.property,a⟩⟩
    rw [eq]
    exact v.preimage continuous_subtype_val
  · exact (h i).around ⟨xh,fun a => (hx.le x.property).2 (mem_iUnion.mpr ⟨i,a⟩)⟩
  · intro i j ne
    exact ((d ne).mono (h i).sub (h j).sub).preimage Subtype.val
  · apply IsEmbedding.subtypeVal.isSimplyConnected_image.mp
    have e : Subtype.val '' N i = W i := by
      exact Subset.antisymm (fun _ ⟨_,ht,eq⟩ => eq ▸ ht)
        (fun x ht => ⟨⟨x,sub i ht⟩,ht,rfl⟩)
    rw [e]
    exact (h i).simple
  · exact (h i).positive.preimage_coe (inter_subset_left.trans (sub i))
  · exact (h i).negative.preimage_coe (inter_subset_left.trans (sub i))
  · intro i x a
    exact (h i).level x.val a

theorem standard_cut_inputs (D : Brunnian.Disks.Parametrized) (p : ExcisionInputs)
    (h₃ : SimplyConnectedSpace ↥(sphere 3)) (h₄ : SimplyConnectedSpace ↥(sphere 4)) :
    CutInputs :=
  ⟨simple_outside D p h₃ h₄,disjoint_strips D⟩

end Bing
end Brunnian
