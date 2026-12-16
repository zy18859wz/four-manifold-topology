module

public import Brunnian.Branched.CollarLift
public import Brunnian.Geometry.Pasting

/-!
# From exterior and face germs to inward germs

A neighborhood of a point on a finite disjoint family of solid pieces
meets only its own piece. The two-sided germ preserves the closed inward
piece because it preserves both the exterior and the common face.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Function Set Filter Topology

variable {H K X Y : Region} {z : V} {u v F g : V → V}

theorem PieceMap.near_face (h : PieceMap H K g) (hK : IsCompact K) (hk : K ⊆ int4 H)
    (hz : z ∈ bd4 H) : NearDiff g H H z := by
  have hm : z ∈ H \ K := ⟨hz.1,fun hx => hz.2 (hk hx)⟩
  have he (t : V) (ht : t ∈ H \ K) : ∀ᶠ x in 𝓝 t, x ∈ H ↔ x ∈ H \ K := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds ht.2] with x hx
    exact ⟨fun h => ⟨h,hx⟩,And.left⟩
  exact (NearDiff.of_local h.localDiff hm).change (he z hm) (he (g z) (h.localDiff.maps hm))

theorem PieceMap.on_face (h : PieceMap H K g) (hK : IsCompact K) (hk : K ⊆ int4 H)
    (hz : z ∈ bd4 H) : NearDiff g (bd4 H) (bd4 H) z := by
  refine (h.near_face hK hk hz).restrict edge_subset edge_subset hz ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  exact ⟨fun ha => ⟨h.maps hx,fun hg => ha.2 ((h.inside _ hx).mp hg)⟩,
    fun hb => ⟨hx,fun hi => hb.2 ((h.inside _ hx).mpr hi)⟩⟩

theorem exterior_on_tube {ι : Type} [Finite ι] {a : ι → V → V} (t : Tubes H X a)
    (hc : IsCompact H) (i : ι) (hz : z ∈ H) :
    ∀ᶠ y in 𝓝 (a i z), y ∈ X \ a i '' int4 H ↔ y ∈ drill H X a := by
  obtain ⟨O,ho,hi,he⟩ := (t.pieces hc).isolate i
  filter_upwards [ho.mem_nhds (hi ⟨z,hz,rfl⟩)] with y hy
  rw [mem_drill]
  refine ⟨fun h => ⟨h.1,fun j hj => ?_⟩,fun h => ⟨h.1,h.2 i⟩⟩
  have hj' := image_mono (f := a j) (show int4 H ⊆ H from inside_subset) hj
  have e : j = i := (t.pieces hc).index hj' (he.le ⟨mem_iUnion.mpr ⟨j,hj'⟩,hy⟩).1
  exact h.2 (e ▸ hj)

theorem tube_iff {x : V} (hx : x ∈ X) :
    x ∈ u '' H ↔ x ∉ X \ u '' int4 H ∨ x ∈ u '' bd4 H := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    by_cases h : z ∈ int4 H
    · exact Or.inl (fun h' => h'.2 ⟨z,h,rfl⟩)
    exact Or.inr ⟨z,⟨hz,h⟩,rfl⟩
  · rintro (h|h)
    · by_contra hn
      exact h ⟨hx,fun hi => hn (image_mono inside_subset hi)⟩
    exact image_mono edge_subset h

theorem face_restriction (hu : IsEmb u H X) (hv : IsEmb v H Y)
    (hg : NearDiff g (bd4 H) (bd4 H) z) (he : ∀ x ∈ bd4 H, F (u x) = v (g x)) :
    NearDiff F (u '' bd4 H) (v '' bd4 H) (u z) := by
  obtain ⟨l,hl,hlu,_⟩ := (hu.onto_image.restrict_image (show bd4 H ⊆ H from edge_subset)).inverse_exists
  have h₁ := NearDiff.of_diff hl (mem_image_of_mem u hg.mem.1)
  have h₂ := NearDiff.of_diff (hv.onto_image.restrict_image edge_subset) hg.mem.2
  have h₃ : NearDiff (v ∘ g) (bd4 H) (v '' bd4 H) (l (u z)) :=
    (hlu hg.mem.1).symm ▸ h₂.comp hg
  refine (h₃.comp h₁).congr ?_
  filter_upwards [eventually_mem_nhdsWithin] with y hy
  obtain ⟨x,hx,rfl⟩ := hy
  exact (he x hx).trans (congrArg (v ∘ g) (hlu hx).symm)

theorem inward_restriction (hu : IsEmb u H X) (hv : IsEmb v H Y)
    (h : NearDiff F X Y (u z))
    (ha : NearDiff F (X \ u '' int4 H) (Y \ v '' int4 H) (u z))
    (hb : NearDiff F (u '' bd4 H) (v '' bd4 H) (u z)) (hz : z ∈ H) :
    NearDiff F (u '' H) (v '' H) (u z) := by
  refine h.restrict hu.maps.image_subset hv.maps.image_subset (mem_image_of_mem u hz) ?_
  filter_upwards [h.saturates sdiff_subset ha,
    h.saturates (image_mono edge_subset |>.trans hu.maps.image_subset) hb,
    eventually_mem_nhdsWithin,h.tendsto self_mem_nhdsWithin] with x h₁ h₂ hx hx'
  rw [tube_iff hx,tube_iff (show F x ∈ Y from hx'),h₁,h₂]

end Brunnian.Branched
