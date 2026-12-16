module

public import Brunnian.StandardDisk.Link
public import Brunnian.StandardDisk.Product

/-!
# Product tubes in the round four-ball

The second disk is the core direction. Removing the open normal disks
leaves the corner tori in the literal compact exterior.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Appendix (E)
open Set Function
open StandardSphere (pad trim pad_disk pad_boundary pad_embedding trim_pad)

variable {m : ℕ} {u : Fin m → E 4 → E 4} {L : Link m}

structure Tubes (L : Link m) (u : Fin m → E 4 → E 4) : Prop where
  emb : ∀ i, EmbeddingOn (u i) Product.box (closed 4)
  disjoint : Pairwise fun i j => Disjoint (u i '' Product.box) (u j '' Product.box)
  proper : ∀ i x, x ∈ Product.box → (u i x ∈ Metric.sphere 0 1 ↔ Product.secondSq x = 1)
  center : ∀ i, u i '' Product.core = Subtype.val '' L.component i

def raw (u : Fin m → E 4 → E 4) : Set (E 4) :=
  closed 4 \ ⋃ i, u i '' Product.normalOpen

def corners (u : Fin m → E 4 → E 4) : Set (E 4) :=
  ⋃ i, u i '' Product.corner

theorem Tubes.corner_subset (h : Tubes L u) : corners u ⊆ raw u := by
  intro y hy
  obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
  refine ⟨(h.emb i).maps hx.1,?_⟩
  intro mem
  obtain ⟨j,z,hz,e⟩ := mem_iUnion.mp mem
  by_cases hij : i = j
  · subst j
    have ex := (h.emb i).inj hz.1 hx.1 e
    subst z
    exact hz.2.ne hx.2.1
  · exact disjoint_left.mp (h.disjoint hij)
      (mem_image_of_mem _ hx.1) ⟨_,hz.1,e⟩

/-- Compatibility with a chart of the hemisphere, tested on the closed product. -/
structure TubeChart (a : V → V) (u : Fin m → E 4 → E 4) (v : Fin m → V → V) : Prop where
  chart : IsDiff a (disk 4) Relative.plus
  emb : ∀ i, EmbeddingOn (u i) Product.box (closed 4)
  coord : ∀ i, IsEmb (v i) Relative.block Relative.plus
  same : ∀ i x, x ∈ Product.box → v i (pad 4 x) = a (pad 4 (u i x))

namespace TubeChart

variable {a : V → V} {v : Fin m → V → V} (h : TubeChart a u v)
include h

theorem image (i : Fin m) {X : Set (E 4)} (s : X ⊆ Product.box) :
    a '' (pad 4 '' (u i '' X)) = v i '' (pad 4 '' X) := by
  rw [← image_comp,← image_comp,← image_comp]
  exact image_congr fun x hx => (h.same i x (s hx)).symm

theorem sub (i : Fin m) {X : Set (E 4)} (s : X ⊆ Product.box) :
    pad 4 '' (u i '' X) ⊆ disk 4 := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact pad_mem (by decide) ((h.emb i).maps (s hx))

theorem disjoint_iff (i j : Fin m) :
    Disjoint (v i '' Relative.block) (v j '' Relative.block) ↔
      Disjoint (u i '' Product.box) (u j '' Product.box) := by
  rw [← Product.box_image,← h.image i Subset.rfl,← h.image j Subset.rfl,
    ← disjoint_image_iff (pad_embedding (by decide : 4 ≤ 10)).injective
      (s := u i '' Product.box) (t := u j '' Product.box)]
  constructor
  · exact fun d => disjoint_left.mpr fun _ hi hj =>
      disjoint_left.mp d (mem_image_of_mem _ hi) (mem_image_of_mem _ hj)
  · intro d
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have p := h.chart.inj (h.sub j Subset.rfl hy) (h.sub i Subset.rfl hx) e
    exact disjoint_left.mp d hx (p ▸ hy)

theorem face_iff (i : Fin m) (x : E 4) (hx : x ∈ Product.box) :
    v i (pad 4 x) ∈ Relative.equator ↔ u i x ∈ Metric.sphere 0 1 := by
  rw [h.same i x hx,← face_of_chart h.chart,
    h.chart.inj.mem_image_iff (sphere_disk_subset 3) (pad_mem (by decide) ((h.emb i).maps hx)),
    ← pad_boundary (by decide : 3 < 10),
    (pad_embedding (by decide : 4 ≤ 10)).injective.mem_set_image]

theorem center_iff (i : Fin m) :
    v i '' Relative.core = Relative.displayed a L.coordinates i ↔
      u i '' Product.core = Subtype.val '' L.component i := by
  have s : Product.core ⊆ Product.box := fun _ hx => hx.1
  rw [← Product.core_image,← h.image i s,Relative.displayed,
    h.chart.inj.image_eq_image_iff (h.sub _ s) (L.coordinates_subset i)]
  change pad 4 '' _ = point '' L.component i ↔ _
  rw [← (pad_embedding (by decide : 4 ≤ 10)).injective.image_injective.eq_iff
    (a := u i '' Product.core) (b := Subtype.val '' L.component i),
    ← image_comp (f := pad 4) (g := Subtype.val)]
  rfl

theorem tubes_iff : Relative.DiskTubes (Relative.displayed a L.coordinates) v ↔ Tubes L u := by
  constructor
  · intro k
    refine ⟨h.emb,fun i j hij => (h.disjoint_iff i j).mp (k.disjoint hij),?_,
      fun i => (h.center_iff i).mp (k.center i)⟩
    intro i x hx
    rw [← h.face_iff i x hx,k.proper i _ (Product.box_image.le (mem_image_of_mem _ hx)),
      Product.second_eq]
  · intro k
    refine ⟨h.coord,fun i j hij => (h.disjoint_iff i j).mpr (k.disjoint hij),?_,
      fun i => (h.center_iff i).mpr (k.center i)⟩
    intro i y hy
    obtain ⟨x,hx,rfl⟩ := Product.box_image.ge hy
    rw [h.face_iff i x hx,Product.second_eq,k.proper i x hx]

theorem raw_image : a '' (pad 4 '' raw u) = Relative.raw v := by
  have s : Product.normalOpen ⊆ Product.box := fun _ hx => hx.1
  have t : pad 4 '' (⋃ i, u i '' Product.normalOpen) ⊆ disk 4 := by
    rw [image_iUnion]
    exact iUnion_subset fun i => h.sub i s
  rw [raw,image_sdiff (pad_embedding (by decide : 4 ≤ 10)).injective,closed,
    pad_disk (by decide : 4 ≤ 10),h.chart.inj.image_sdiff_subset t,h.chart.image,
    image_iUnion,image_iUnion]
  simp only [Relative.raw,h.image _ s,Product.normalOpen_image]

theorem corners_image : a '' (pad 4 '' corners u) = Relative.corners v := by
  have s : Product.corner ⊆ Product.box := fun _ hx => hx.1
  rw [corners,image_iUnion,image_iUnion]
  simp only [Relative.corners,h.image _ s,Product.corner_image]

end TubeChart

variable {a : V → V} {v : Fin m → V → V}

theorem Tubes.in_chart (h : Tubes L u) (ha : IsDiff a (disk 4) Relative.plus) :
    ∃ v, TubeChart a u v ∧ Relative.DiskTubes (Relative.displayed a L.coordinates) v := by
  let h4 : 4 ≤ 10 := by decide
  let b (i : Fin m) := pad 4 ∘ u i ∘ trim h4
  have k (i : Fin m) : IsEmb (b i) Relative.block (disk 4) := by
    rw [← Product.box_image,← pad_disk h4]
    exact ((Represents.canonical h4 (u i) Product.box).emb_iff h4 h4).mpr (h.emb i)
  have c : TubeChart a u (fun i => a ∘ b i) :=
    ⟨ha,h.emb,fun i => ha.toIsEmb.comp (k i),fun i x _ => by simp [b]⟩
  exact ⟨_,c,c.tubes_iff.mpr h⟩

theorem recover_tubes (ha : IsDiff a (disk 4) Relative.plus)
    (hv : Relative.DiskTubes (Relative.displayed a L.coordinates) v) :
    ∃ u, Tubes L u ∧ TubeChart a u v := by
  let h4 : 4 ≤ 10 := by decide
  obtain ⟨b,hb,_,hr⟩ := ha.inverse_exists
  let u i := trim h4 ∘ (b ∘ v i) ∘ pad 4
  have k (i : Fin m) : IsEmb (b ∘ v i) (pad 4 '' Product.box) (pad 4 '' closed 4) := by
    rw [Product.box_image,closed,pad_disk h4]
    exact hb.toIsEmb.comp (hv.emb i)
  have p (i : Fin m) : Represents (b ∘ v i) (u i) Product.box :=
    Represents.recover h4 (k i).maps
  have c : TubeChart a u v := by
    refine ⟨ha,fun i => ((p i).emb_iff h4 h4).mp (k i),hv.emb,?_⟩
    intro i x hx
    rw [← p i x hx,comp_apply,hr ((hv.emb i).maps
      (Product.box_image.le (mem_image_of_mem _ hx)))]
  exact ⟨u,c.tubes_iff.mp hv,c⟩

end Brunnian.StandardDisk
