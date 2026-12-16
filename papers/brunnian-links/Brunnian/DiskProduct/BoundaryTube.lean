module

public import Brunnian.DiskProduct.Inclusions
public import Brunnian.Relative.Complement

/-!
# The compact exterior on the equator

For an arbitrary system of smooth disk tubes in the upper hemisphere,
restricting each tube to D² × S¹ gives a smooth solid torus in the
equator. Its zero section is the actual intrinsic boundary of the
corresponding disk. The part of the drilled hemisphere on the equator
is precisely the complement of their open normal disks.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Set Function Relative Puncture KnotUnits Stereo

def insertCore (x : V) := pt 0 0 (x 0) (x 1) 0
def takeCore (x : V) := pt (x 2) (x 3) 0 0 0

theorem take_plane (p : V) : takeCore p ∈ plane 2 := by
  intro j hj
  unfold takeCore pt
  split_ifs <;> first | rfl | omega

theorem insert_sq (p : V) : squareSum 2 4 (insertCore p) = squareSum 0 2 p := by
  rw [squareSum02]
  norm_num [squareSum,Fin.sum_univ_succ]
  rfl

theorem take_sq (p : V) : squareSum 0 2 (takeCore p) = squareSum 2 4 p := by
  rw [squareSum02]
  norm_num [squareSum,Fin.sum_univ_succ]
  rfl

theorem core_back {p : V} (hp : p ∈ core) : insertCore (takeCore p) = p := by
  have e := unpack4 hp.1.1
  rw [hp.2.1,hp.2.2] at e
  exact e

theorem core_diff : IsDiff insertCore (disk 2) core := by
  refine ⟨⟨fun p hp => ?_,?_,takeCore,fun p hp => ?_,?_⟩,fun p hp => ?_⟩
  · refine ⟨⟨pt_plane4 _ _ _ _,?_,(insert_sq p).le.trans hp.2⟩,rfl,rfl⟩
    rw [squareSum02]
    change (0:ℝ)^2 + 0^2 ≤ 1
    norm_num
  · unfold insertCore
    apply SmoothOn.point <;> exact .of_contDiff (by fun_prop)
  · have e := unpack4 (disk2_subset hp).1
    rw [hp.1 2 (by decide),hp.1 3 (by decide)] at e
    exact e
  · unfold takeCore
    apply SmoothOn.point <;> exact .of_contDiff (by fun_prop)
  · exact ⟨_,⟨take_plane p,(take_sq p).le.trans hp.1.2.2⟩,core_back hp⟩

theorem core_edge : Brunnian.edge 2 core = rim ∩ core := by
  rw [← core_diff.image_edge 2,standard_disks.edge2]
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    have a := core_diff.maps (show q ∈ disk 2 from ⟨hq.1,hq.2.le⟩)
    exact ⟨⟨a.1,(insert_sq q).trans hq.2⟩,a⟩
  · rintro ⟨hr,hc⟩
    exact ⟨_,⟨take_plane p,(take_sq p).trans hr.2⟩,core_back hc⟩

variable {ι : Type} {L : ι → Region} {u : ι → V → V}

theorem restrict_to_rim (h : DiskTubes L u) (i : ι) {A : Region} (a : A ⊆ block) :
    u i '' (rim ∩ A) = u i '' A ∩ Relative.equator := by
  ext p
  constructor
  · rintro ⟨q,⟨hr,hq⟩,rfl⟩
    exact ⟨mem_image_of_mem _ hq,(h.proper i q hr.1).mpr hr.2⟩
  · rintro ⟨⟨q,hq,rfl⟩,he⟩
    exact ⟨q,⟨⟨a hq,(h.proper i q (a hq)).mp he⟩,hq⟩,rfl⟩

theorem solid_torus (h : DiskTubes L u) (i : ι) : IsEmb (u i) rim Relative.equator :=
  (h.emb i).restrict (fun _ hx => hx.1) (fun x hx => (h.proper i x hx.1).mpr hx.2)

theorem solid_core (h : DiskTubes L u) (i : ι) :
    u i '' (rim ∩ core) = Brunnian.edge 2 (L i) ∧
    Brunnian.edge 2 (L i) = L i ∩ Relative.equator := by
  have e : u i '' (rim ∩ core) = Brunnian.edge 2 (L i) := by
    rw [← core_edge,← h.center i]
    exact ((h.emb i).onto_image.restrict_image (show core ⊆ block from fun _ hx => hx.1)).image_edge 2
  exact ⟨e,e.symm.trans ((restrict_to_rim h i (show core ⊆ block from fun _ hx => hx.1)).trans
    (by rw [h.center]))⟩

theorem solid_open (h : DiskTubes L u) (i : ι) :
    ∃ O : Region, IsOpen O ∧ u i '' (rim ∩ normalOpen) = Relative.equator ∩ O := by
  obtain ⟨O,o,e⟩ := rel_open h i
  refine ⟨O,o,?_⟩
  rw [restrict_to_rim h i (show normalOpen ⊆ block from fun _ hx => hx.1),e,inter_comm,← inter_assoc,
    inter_eq_self_of_subset_left equator_sub]

theorem compact_equator (h : DiskTubes L u) :
    IsCompact (raw u ∩ Relative.equator) ∧
    raw u ∩ Relative.equator = Relative.equator \ ⋃ i, u i '' (rim ∩ normalOpen) := by
  refine ⟨h.compact_raw.inter_right (closed_plus.inter closed_minus),?_⟩
  have e (i) := restrict_to_rim h i (show normalOpen ⊆ block from fun _ hx => hx.1)
  simp only [e,← iUnion_inter,raw]
  ext p
  exact ⟨fun a => ⟨a.2,fun b => a.1.2 b.1⟩,fun a =>
    ⟨⟨equator_sub a.1,fun b => a.2 ⟨b,a.1⟩⟩,a.1⟩⟩

end Brunnian.DiskProduct
