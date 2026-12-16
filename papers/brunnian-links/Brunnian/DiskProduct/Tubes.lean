module

public import Brunnian.DiskProduct.Affine

/-!
# The standard disk system and the literal drilled hemisphere

The round product fibers give parallel disks. Their affine tubes are smooth
through the ambient rounding, since they avoid the outer corner. Under any
hemisphere chart the product exterior has image the literal compact exterior
with corners used in the relative theory.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct.Holes
open Relative KnotUnits Set Function Topology

variable {ι : Type} (H : Holes ι)

def Δ (i : ι) : Region := Fibers.round '' Fibers.fiber (coord (H.q i))
def tube (f : V → V) (i : ι) := f ∘ Fibers.round ∘ H.affine i
def half (f : V → V) := f ∘ H.rounded

theorem centers : Injective H.q := by
  intro i j h
  by_contra n
  have e := H.apart i j n
  rw [h,dist_self] at e
  exact (add_pos (H.pos i) (H.pos j)).not_gt e

theorem parallel : ParallelDisks H.Δ := by
  refine ⟨coord ∘ H.q,id,coord_injective.comp H.centers,fun i => ?_,.id _,fun i => ?_,
    fun i => image_id _⟩
  · rw [comp_apply,← norm_square]
    have h := H.small i
    have u := H.pos i
    nlinarith [norm_nonneg (H.q i)]
  · exact image_subset_iff.mpr fun _ h => Fibers.maps_round h.1

variable {f : V → V} {W : Region}

theorem tube_emb (h : IsDiff f (disk 4) W) (i : ι) : IsEmb (H.tube f i) block W :=
  h.toIsEmb.comp ((Fibers.off_corner.toIsEmb.restrict Subset.rfl
    (fun _ hx => Fibers.maps_round hx.1)).comp (H.smooth_affine i))

theorem tube_disjoint (h : IsDiff f (disk 4) W) :
    Pairwise (fun i j => Disjoint (H.tube f i '' block) (H.tube f j '' block)) := by
  intro i j n
  apply disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,e⟩
  have b := (H.affine_maps i hp).1
  have c := (H.affine_maps j hq).1
  have a := Fibers.top.inj c b (h.inj (Fibers.maps_round c) (Fibers.maps_round b) e)
  exact disjoint_left.mp (H.disjoint n) (H.radius i hp) (a ▸ H.radius j hq)

theorem tube_center (f : V → V) (i : ι) : H.tube f i '' core = f '' H.Δ i := by
  rw [tube,image_comp,image_comp,H.core_image]
  rfl

theorem disk_tubes (h : IsDiff f (disk 4) plus) : DiskTubes (displayed f H.Δ) (H.tube f) := by
  refine ⟨H.tube_emb h,H.tube_disjoint h,fun i p hp => ?_,H.tube_center f⟩
  have a := (H.affine_maps i hp).1
  rw [tube,comp_apply,comp_apply,on_equator h (Fibers.maps_round a),rounded_boundary a,
    or_iff_right (H.strictly_inside i hp).ne,snd_eq,unit_square]
  rfl

theorem half_cont (h : IsDiff f (disk 4) W) : Continuous (H.half f) :=
  h.smooth.continuousOn.comp_continuous H.rounded.continuous H.rounded_mem

theorem half_inj (h : IsDiff f (disk 4) W) : Injective (H.half f) :=
  fun _ _ e => H.rounded_injective (h.inj (H.rounded_mem _) (H.rounded_mem _) e)

theorem half_closed (h : IsDiff f (disk 4) W) : IsClosedEmbedding (H.half f) := by
  let _ := isCompact_iff_compactSpace.mp H.compact
  exact (H.half_cont h).isClosedEmbedding (H.half_inj h)

theorem range_half (h : IsDiff f (disk 4) W) :
    range (H.half f) = W \ ⋃ i, H.tube f i '' normalOpen := by
  ext y
  have k := h.top.comp Fibers.top
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨h.maps (H.rounded_mem p),fun h' => ?_⟩
    obtain ⟨i,x,hx,e⟩ := mem_iUnion.mp h'
    have a := k.inj (H.affine_maps i hx.1).1 (H.pack_mem p) e
    exact (H.range_pack.le (mem_range_self p)).2 (mem_iUnion.mpr ⟨i,x,hx,a⟩)
  · rintro ⟨hy,hn⟩
    obtain ⟨x,hx,rfl⟩ := k.onto hy
    have a : x ∈ range H.pack := by
      refine H.range_pack.ge ⟨hx,fun u => ?_⟩
      obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp u
      exact hn (mem_iUnion.mpr ⟨i,z,hz,rfl⟩)
    obtain ⟨p,rfl⟩ := a
    exact ⟨p,rfl⟩

theorem raw_range (h : IsDiff f (disk 4) plus) : range (H.half f) = raw (H.tube f) :=
  H.range_half h

end Brunnian.DiskProduct.Holes
