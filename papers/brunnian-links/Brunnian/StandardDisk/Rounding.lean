module

public import Brunnian.StandardDisk.Interior
public import Brunnian.StandardDisk.Tubes

/-!
# Compact rounded exteriors in Euclidean four-space

The map from the literal exterior is a homeomorphism. It is a
diffeomorphism of the open interiors and off the corner tori.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function
open Appendix (E)
open StandardSphere (pad trim pad_embedding pad_trim pad_disk)

structure Rounding (A C D : Set (E 4)) : Prop where
  compact : IsCompact D
  connected : IsPathConnected D
  subset : D ⊆ A
  charts : SmoothBoundary D
  round : ∃ g : E 4 → E 4, (∃ e : A ≃ₜ D, ∀ x : A, g x.val = (e x).val) ∧
    DiffeomorphismOn g (interior A) (interior D) ∧
    DiffeomorphismOn g (A \ C) (D \ g '' C)

variable {m : ℕ} {L : Link m} {A C D : Set (E 4)} {X Y : Region} {a : V → V} {Z : Four}

def Link.Exterior (L : Link m) (D : Set (E 4)) : Prop :=
  ∃ u, Tubes L u ∧ Rounding (raw u) (corners u) D

theorem Link.Exterior.properties (h : L.Exterior D) :
    IsCompact D ∧ IsPathConnected D ∧ D ⊆ closed 4 ∧ SmoothBoundary D := by
  obtain ⟨_,_,r⟩ := h
  exact ⟨r.compact,r.connected,r.subset.trans sdiff_subset,r.charts⟩

theorem Rounding.of_map (hc : IsCompact D) (hp : IsPathConnected D)
    (sub : D ⊆ A) (charts : SmoothBoundary D) (s : C ⊆ A)
    (ht : TopIso a (pad 4 '' A) (pad 4 '' D))
    (hi : IsDiff a (int4 (pad 4 '' A)) (int4 (pad 4 '' D)))
    (ho : IsDiff a ((pad 4 '' A) \ pad 4 '' C) ((pad 4 '' D) \ a '' (pad 4 '' C))) :
    Rounding A C D := by
  let h4 : 4 ≤ 10 := by decide
  have p := Represents.recover h4 ht.maps
  refine ⟨hc,hp,sub,charts,_,p.homeo h4 h4 ht,?_,?_⟩
  · apply ((p.mono interior_subset).diff_iff h4 h4).mp
    rw [pad_interior h4,pad_interior h4]
    exact hi
  · apply ((p.mono sdiff_subset).diff_iff h4 h4).mp
    rw [image_sdiff (pad_embedding h4).injective,image_sdiff (pad_embedding h4).injective,
      ← (p.mono s).image]
    exact ho

/-- Pull a rounding back along any chosen chart, keeping the prescribed
corner set and identifying the entire rounded exterior. -/
theorem recover_rounding (ha : IsDiff a (pad 4 '' A) X)
    (s : C ⊆ A) (he : a '' (pad 4 '' C) = Y) (r : Relative.Rounding X Y Z) :
    ∃ D, Rounding A C D ∧ IsDiff a (pad 4 '' D) Z.pts := by
  let h4 : 4 ≤ 10 := by decide
  obtain ⟨b,hb,_,right⟩ := ha.inverse_exists
  let D := trim h4 '' (b '' Z.pts)
  have t : b '' Z.pts ⊆ pad 4 '' A := (image_mono r.subset).trans hb.image.le
  have e : pad 4 '' D = b '' Z.pts := by
    unfold D
    rw [← image_comp]
    exact (image_congr (show EqOn (pad 4 ∘ trim h4) id (b '' Z.pts) from
      fun _ hy => pad_trim h4 (pad_plane_subset _ (t hy)))).trans (image_id _)
  have d : D ⊆ A := (image_subset_image_iff (pad_embedding h4).injective).mp (e.le.trans t)
  have ib : IsDiff b Z.pts (pad 4 '' D) := hb.toIsEmb.on_image r.subset e.symm
  have ia : IsDiff a (pad 4 '' D) Z.pts := by
    apply ha.toIsEmb.on_image (image_mono d)
    rw [e,(right.mono r.subset).image_image]
  have k := ib.smooth.continuousOn
  have compact : IsCompact D :=
    (r.compact.image_of_continuousOn k).image (trim h4).continuous
  have path : IsPathConnected D :=
    ((isPathConnected_iff_pathConnectedSpace.mpr Z.pc).image' k).image (trim h4).continuous
  have charts := (smoothBoundary_iff D).mpr (ib.manifoldDim Z.manifold)
  obtain ⟨g,hg,hi,ho⟩ := r.round
  refine ⟨D,Rounding.of_map compact path d charts s
    (ib.top.comp (hg.comp ha.top)) ((ib.on_inside 4).comp (hi.comp (ha.on_inside 4))) ?_,ia⟩
  have se : Y ⊆ X := he.ge.trans ((image_mono (image_mono s)).trans ha.image.le)
  rw [image_comp,image_comp,he]
  exact (ib.sdiff ((image_mono se).trans hg.image.le) rfl).comp
    (ho.comp (ha.sdiff (image_mono s) he))

theorem recover_exterior (h : Relative.DiskExterior L.coordinates Z) :
    ∃ D, L.Exterior D ∧ Diffeomorphic (pad 4 '' D) Z.pts := by
  obtain ⟨_,a,v,ha,hv,r⟩ := h
  obtain ⟨u,hu,c⟩ := recover_tubes ha hv
  have sub : pad 4 '' raw u ⊆ disk 4 := by
    rw [← pad_disk (by decide : 4 ≤ 10)]
    exact image_mono sdiff_subset
  obtain ⟨D,d,e⟩ := recover_rounding (ha.toIsEmb.on_image sub c.raw_image)
    hu.corner_subset c.corners_image r
  exact ⟨D,⟨u,hu,d⟩,a,e⟩

end Brunnian.StandardDisk
