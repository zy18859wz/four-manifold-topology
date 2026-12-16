module

public import Brunnian.Disk.CrestChart

/-!
# The rounded exterior is a connected smooth four-manifold

Away from the torus, use the open complement or the chart at the
inner radius of a product tube. Transfer these charts through the
rounding. Along the new torus use the two squared-radius coordinates.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube

open Set Function Fibers Branched Partner ContinuousMap

variable {ι : Type} [Finite ι] {L : ι → Region} {u : ι → V → V}
    {R : ℝ} {x : V}

omit [Finite ι] in
theorem aperture_eq (h : DiskTubes L u) (R : ℝ) :
    installed u (aperture R) = plus \ locus u (strip R) := by
  have a : aperture R = block \ strip R := by
    ext z
    exact ⟨fun h => ⟨h.1,fun e => h.2.not_ge e.2⟩,
      fun h => ⟨h.1,lt_of_not_ge fun b => h.2 ⟨h.1,b⟩⟩⟩
  rw [a,installed_compl h (A := strip R) (fun _ g => g.1)]

theorem sharp_model (h : DiskTubes L u) (p : 0 < R) (q : R < 1)
    (hx : x ∈ installed u (sharp R)) (off : x ∉ locus u (torus R)) :
    ModeledAt (installed u (sharp R)) (half 4) x := by
  by_cases b : x ∈ locus u (strip R)
  · obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp b
    have a := (at_installed h (Bend.sharp_block _) i hz.1).mp hx
    have e : fstSq z = R := le_antisymm hz.2 a.2
    have s : sndSq z < 1 := ((block_iff.mp hz.1).2.2).lt_of_ne
      (fun v => off (mem_iUnion.mpr ⟨i,z,⟨hz.1,e,v⟩,rfl⟩))
    exact installed_model h (Bend.sharp_block _) i a (e.trans_lt q)
      (inner_model p q ⟨hz.1,e⟩ s)
  have m := chart_plus.manifoldDim (manifold_disk (by decide) (by decide))
  have y := installed_sub h (Bend.sharp_block R)
  have c := compact_union h (E := strip R) (fun _ hz => hz.1) (compact_strip _)
  have s : plus \ locus u (strip R) ⊆ installed u (sharp R) :=
    (aperture_eq h R).ge.trans (installed_mono _ (open_sharp _))
  exact (m.2.2 _ (y hx)).localize c.isClosed.isOpen_compl b
    (Subset.antisymm (fun _ h => ⟨s h,h.2⟩) (inter_subset_inter y Subset.rfl))

namespace Bend

variable (q : Bend R) (h : DiskTubes L u)
include h

theorem manifold : ManifoldDim 4 (installed u q.rounded) := by
  refine ⟨by decide,by decide,fun x hx => ?_⟩
  by_cases c : x ∈ locus u q.crest
  · obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp c
    exact installed_model h (q.rounded_sharp.trans (sharp_block _)) i hz.1
      (q.patch_mem hz).1.1.1.2 (q.crest_model hz)
  have d := q.installed_off h
  rw [q.installed_image h] at d
  obtain ⟨z,hz,rfl⟩ := d.onto ⟨hx,c⟩
  have a := (compact_union h (E := torus R) (fun _ hz => hz.1)
    (compact_torus _)).isClosed.isOpen_compl
  have b := (compact_union h (E := q.crest) (fun _ hz => hz.1.1.1)
    q.compact_crest).isClosed.isOpen_compl
  have top : R < 1 := by linarith [q.small,q.cut]
  have sm := sharp_model h q.pos top hz.1 hz.2
  have pm := (d.modeledAt_iff (P := half 4) hz).mp
    (sm.localize a hz.2 (by rw [sdiff_eq,inter_assoc,inter_self]))
  exact pm.localize b c (by rw [sdiff_eq,inter_assoc,inter_self])

omit h in
theorem connected_by_equiv {A B : Region} (e : A ≃ₕ B) (p : PathConnectedSpace B) :
    PathConnectedSpace A := by
  obtain ⟨k⟩ := e.left_inv
  have a (x : A) : Joined (e.symm (e x)) x := ⟨k.evalAt x⟩
  exact ⟨⟨e.symm (Classical.arbitrary B)⟩,fun x y => (a x).symm.trans
    (((PathConnectedSpace.joined (e x) (e y)).map e.symm.continuous).trans (a y))⟩

theorem punctured_path : PathConnectedSpace ↥(plus \ ⋃ i, L i) := by
  obtain ⟨P,hp⟩ := plus_model standard_disks
  have c (i) : IsClosed (L i) := by
    rw [← h.center i]
    exact (compact_core.image_of_continuousOn
      ((h.emb i).smooth.continuousOn.mono (fun _ k => k.1))).isClosed
  have g := Puncture.connected h (hp ▸ P.isConnected) Subset.rfl c
    (fun i => Puncture.connected_at h i Subset.rfl
      (fun _ hz => iff_of_true ((h.emb i).maps hz) hz) Puncture.block_path)
  obtain ⟨B,b⟩ := Puncture.model hp (isClosed_iUnion_of_finite c) g
  exact b ▸ B.pc

theorem body : ∃ B : Four, B.pts = installed u q.rounded := by
  have top : R < 1 := by linarith [q.small,q.cut]
  obtain ⟨_,e,_⟩ := h.radial q.pos top
  obtain ⟨k,_⟩ := q.inclusion h
  have a := connected_by_equiv (k.trans e) (punctured_path h)
  exact body_of_path (q.manifold h) (isPathConnected_iff_pathConnectedSpace.mpr a)

end Bend
end Brunnian.Relative.Tube
