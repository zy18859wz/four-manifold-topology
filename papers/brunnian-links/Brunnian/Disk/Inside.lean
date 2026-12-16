module

public import Brunnian.Disk.Regions

/-!
# Intrinsic interiors after omitting a face

A decrease in the normal radius tests whether a point is interior in
the entire 4-manifold. This works at the sharp and rounded faces alike.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube

open Set Function Topology Fibers Branched Partner SphericalCharts

variable {ι : Type} {L : ι → Region} {u : ι → V → V}
    {A E : Region} {R : ℝ} {z : V} (h : DiskTubes L u)
include h

theorem inward_radius (a : A ⊆ block) (i : ι) (hz : z ∈ block)
    (hi : u i z ∈ int4 (installed u A)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ stretch t 1 z ∈ A := by
  have mp := chart_plus.manifoldDim (manifold_disk (by decide) (by decide))
  obtain ⟨O,ho,hxO,e,_⟩ := local_inside (installed_sub h a) mp hi
  obtain ⟨U,hu,hzU,s⟩ := preimage_open_at (h.emb i).smooth.continuousOn hz ho hxO
  have c : Continuous (fun t : ℝ => stretch t 1 z) :=
    stretch_smooth.continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have p : (fun t : ℝ => stretch t 1 z) ⁻¹' U ∈ 𝓝 1 :=
    c.continuousAt.preimage_mem_nhds (hu.mem_nhds (by rw [stretch_one hz.1]; exact hzU))
  obtain ⟨b,d,hd,q⟩ := mem_nhds_iff_exists_Ioo_subset.mp p
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hd.1 (show (0:ℝ) < 1 from zero_lt_one))
  obtain ⟨l,g⟩ := max_lt_iff.mp ht
  have m := stretch_block g ht'.le hz
  exact ⟨t,g,ht',(at_installed h a i m).mp
    (e.le ⟨(h.emb i).maps m,s ⟨m,q ⟨l,ht'.trans hd.2⟩⟩⟩).1⟩

theorem omit_face [Finite ι] (a : A ⊆ block) (b : E ⊆ block) (c : IsCompact E)
    (reject : ∀ z ∈ E, ∀ t : ℝ, 0 < t → t < 1 → stretch t 1 z ∉ A) :
    int4 (installed u (A \ E)) = int4 (installed u A) := by
  have cc := (compact_union h b c).isClosed
  rw [installed_delete h a b]
  change inside 4 (installed u A ∩ (locus u E)ᶜ) = _
  rw [inside_inter_open 4 _ cc.isOpen_compl]
  refine inter_eq_self_of_subset_left fun y hy p => ?_
  obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp p
  obtain ⟨t,ht,ht',k⟩ := inward_radius h a i (b hz) hy
  exact reject _ hz _ ht ht' k

theorem sharp_inside [Finite ι] (hp : 0 < R) :
    int4 (installed u (aperture R)) = int4 (installed u (sharp R)) := by
  have e : aperture R = sharp R \ innerFace R := by
    ext z
    exact ⟨fun q => ⟨⟨q.1,q.2.le⟩,fun g => q.2.ne' g.2⟩,
      fun q => ⟨q.1.1,q.1.2.lt_of_ne fun g => q.2 ⟨q.1.1,g.symm⟩⟩⟩
  rw [e]
  apply omit_face h (A := sharp R) (E := innerFace R) (fun _ h => h.1) (fun _ h => h.1) (compact_face R)
  intro z hz t ht ht' w
  have b := w.2
  rw [first_stretch,hz.2] at b
  exact b.not_gt (mul_lt_of_lt_one_left hp (by nlinarith))

end Brunnian.Relative.Tube
