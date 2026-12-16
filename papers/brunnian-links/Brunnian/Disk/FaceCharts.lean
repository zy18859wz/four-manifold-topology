module

public import Brunnian.Disk.Bending

/-!
# Local half-space charts for the exterior

An embedding of an open part of the 4-plane in itself is open. It
therefore suffices to exhibit smooth radius coordinates with smooth
left inverse taking the relevant inequality to a disk inequality.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube

open Set Function Filter Topology Fibers Branched Partner Packing

variable {X Y A U : Region} {f : V → V} {x : V} {R : ℝ}

theorem transfer (h : NearDiff f X Y x) :
    ModeledAt X (half 4) x ↔ ModeledAt Y (half 4) (f x) := by
  obtain ⟨U,W,hu,hw,hx,d⟩ := h
  have m := d.modeledAt_iff (P := half 4) hx
  exact ⟨fun a => (m.mp (a.localize hu hx.2 (by rw [inter_assoc,inter_self]))).localize
    hw (d.maps hx).2 (by rw [inter_assoc,inter_self]),
    fun b => (m.mpr (b.localize hw (d.maps hx).2 (by rw [inter_assoc,inter_self]))).localize
      hu hx.2 (by rw [inter_assoc,inter_self])⟩

def normalDisk : Region := {z ∈ plane 4 | fstSq z ≤ 1}

theorem normal_manifold : ManifoldDim 4 normalDisk := by
  have e : normalDisk = Packing.prod 2 (disk 2) (plane 2) := by
    ext z
    change z ∈ plane 4 ∧ fstSq z ≤ 1 ↔
      (left 2 z ∈ plane 2 ∧ squareSum 0 2 (left 2 z) ≤ 1) ∧ right 2 z ∈ plane 2
    rw [left_sq,first_eq,← Puncture.plane_eq]
    tauto
  rw [e]
  have m := slab_manifold
  rw [slab_eq] at m
  exact (swap_diff (m := 2) (n := 2) (X := plane 2) (Y := disk 2)
    (by decide) Subset.rfl (fun _ h => h.1)).manifoldDim m

theorem chart_model (sa : A ⊆ plane 4) (hu : IsOpen U) (hx : x ∈ A ∩ U)
    (d : IsEmb f (plane 4 ∩ U) (plane 4))
    (e : ∀ z ∈ plane 4 ∩ U, z ∈ A ↔ fstSq (f z) ≤ 1) :
    ModeledAt A (half 4) x := by
  obtain ⟨W,hw,g⟩ := plane_open d hu
  have p : NearDiff f (plane 4) (plane 4) x :=
    ⟨U,W,hu,hw,⟨sa hx.1,hx.2⟩,d.on_image Subset.rfl g⟩
  have q : NearDiff f A normalDisk x := by
    refine p.restrict sa (fun _ h => h.1) hx.1 ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hx.2)]
      with z hz hzu
    exact (e z ⟨hz,hzu⟩).trans (and_iff_right (d.maps ⟨hz,hzu⟩)).symm
  exact (transfer q).mpr (normal_manifold.2.2 _ q.mem.2)

theorem installed_model {ι : Type} {L : ι → Region} {u : ι → V → V}
    (h : DiskTubes L u) (a : A ⊆ block) (i : ι) (hx : x ∈ A) (b : fstSq x < 1)
    (m : ModeledAt A (half 4) x) : ModeledAt (installed u A) (half 4) (u i x) := by
  obtain ⟨O,ho,hxO,s⟩ := Puncture.normal_local h i (normal_iff.mpr ⟨a hx,b⟩)
  have p : NearDiff (u i) block plus x := by
    refine (NearDiff.of_diff (h.emb i).onto_image (a hx)).change
      (Eventually.of_forall fun _ => Iff.rfl) ?_
    filter_upwards [ho.mem_nhds hxO] with y hy
    exact ⟨fun g => image_mono (show normalOpen ⊆ block from fun _ w => w.1) (s ⟨g,hy⟩),
      fun g => (h.emb i).maps.image_subset g⟩
  have q := p.restrict a (installed_sub h a) hx
    (show ∀ᶠ z in 𝓝[block] x, z ∈ A ↔ u i z ∈ installed u A by
      filter_upwards [self_mem_nhdsWithin] with z hz using (at_installed h a i hz).symm)
  exact (transfer q).mp m

def flipRadius (R : ℝ) (z : V) := normal (1 + R - fstSq z) z

theorem flip_sm {A : Region} (a : ∀ z ∈ A, 0 < fstSq z) (b : ∀ z ∈ A, 0 < 1 + R - fstSq z) :
    SmoothOn (flipRadius R) A :=
  normal_sm ((SmoothOn.const _).sub (.of_contDiff first_sm)) (SmoothOn.id _) b a

theorem inner_model (p : 0 < R) (q : R < 1) (hx : x ∈ innerFace R) (b : sndSq x < 1) :
    ModeledAt (sharp R) (half 4) x := by
  let O := {z : V | 0 < fstSq z} ∩ {z : V | fstSq z < 1} ∩ {z : V | sndSq z < 1}
  have ho : IsOpen O := ((isOpen_lt continuous_const first_sm.continuous).inter
    (isOpen_lt first_sm.continuous continuous_const)).inter
    (isOpen_lt second_sm.continuous continuous_const)
  have pos (z) (hz : z ∈ plane 4 ∩ O) : 0 < 1 + R - fstSq z := by
    linarith [show fstSq z < 1 from hz.2.1.2]
  have e (z) (hz : z ∈ plane 4 ∩ O) :
      fstSq (flipRadius R z) = 1 + R - fstSq z := first_normal (pos z hz) hz.2.1.1
  have k : IsEmb (flipRadius R) (plane 4 ∩ O) (plane 4) := by
    refine ⟨fun _ _ => normal_plane _ _,flip_sm (fun _ h => h.2.1.1) pos,
      flipRadius R,?_,flip_sm ?_ ?_⟩
    · intro z hz
      rw [flipRadius,e z hz,sub_sub_cancel]
      exact normal_cancel hz.1 (pos z hz) hz.2.1.1
    · rintro _ ⟨z,hz,rfl⟩
      rw [e z hz]
      exact pos z hz
    · rintro _ ⟨z,hz,rfl⟩
      rw [e z hz,sub_sub_cancel]
      exact hz.2.1.1
  have hxO : x ∈ O := ⟨⟨p.trans_eq hx.2.symm,hx.2.trans_lt q⟩,b⟩
  refine chart_model (A := sharp R) (fun _ h => h.1.1) ho ⟨⟨hx.1,hx.2.ge⟩,hxO⟩ k ?_
  intro z hz
  rw [e z hz]
  exact ⟨fun h => by linarith [h.2],
    fun h => ⟨block_iff.mpr ⟨hz.1,hz.2.1.2.le,hz.2.2.le⟩,by linarith⟩⟩

end Brunnian.Relative.Tube
