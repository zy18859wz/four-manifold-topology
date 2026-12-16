module

public import Brunnian.Satellite.Construction
public import Brunnian.Geometry.Pasting

/-!
# The circle exterior and the separating hypersurface

We identify both sides of the satellite cut on the actual subsets.
The image of the companion exterior lies strictly in the interior, and
the map on the common boundary is fixed by the original identification.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

variable {ι : Type} {M : Four} {K : Tubed M} {w : FreeGroup ι}
    {U D : LinkData ι} {t : V → V}

theorem axis_boundary (P : AxisInputs) (ht : IsEmb t handle (sphere 4)) :
    bd4 (sphere 4 \ t '' int4 handle) = t '' seam := by
  obtain ⟨S,hS,c,sc⟩ := P.link.round
  have a : IsEmb t handle S.pts := by rw [hS]; exact ht
  have b : IsEmb Round.h handle S.pts := by rw [hS]; exact Round.h_emb
  have hi : int4 S.pts = S.pts := Body.int_eq_of_closed c
  obtain ⟨g,hg,he,_⟩ := P.motion.move (by rw [hi]; exact a) (by rw [hi]; exact b)
    (tube_core_trivial P sc a) (tube_core_trivial P sc b)
  rw [hS] at hg
  have hh := hg.toIsEmb.on_image ht.maps.image_subset he
  have him : g '' (t '' int4 handle) = Round.h '' int4 handle := by
    rw [ht.onto_image.image_inside 4,Round.h_emb.onto_image.image_inside 4]
    exact hh.image_inside 4
  have hem : g '' (t '' seam) = Round.h '' seam := by
    rw [← P.std.boundary,bd4,ht.onto_image.image_edge 4,Round.h_emb.onto_image.image_edge 4]
    exact hh.image_edge 4
  have d := hg.sdiff ((image_mono inside_subset).trans ht.maps.image_subset) him
  have e : Round.k '' seam = bd4 (sphere 4 \ Round.h '' int4 handle) := by
    rw [← P.shapes.capFace]
    exact (Round.cap_cut P.std).image_edge 4
  apply (hg.inj.image_eq_image_iff (edge_subset.trans sdiff_subset)
    ((image_mono seam_subset_handle).trans ht.maps.image_subset)).mp
  rw [hem,show g '' bd4 (sphere 4 \ t '' int4 handle) = bd4 (sphere 4 \ Round.h '' int4 handle) from d.image_edge 4,← e]
  exact image_congr (fun _ hz => (Round.seam_agree hz).symm)

namespace Satellite
variable (S : Satellite K w U D)

theorem seam_image (P : AxisInputs) : S.f '' (S.t '' seam) = bd4 K.ext.pts := by
  rw [← axis_boundary P S.solid,K.boundary,← P.shapes.capFace,bd4,
    S.identify.image_edge 4,K.emb.onto_image.image_edge 4]

theorem seam_diff (P : AxisInputs) : IsDiff (S.f ∘ S.t) seam (bd4 K.ext.pts) := by
  have sub : S.t '' seam ⊆ sphere 4 \ S.t '' int4 handle := by
    rw [← axis_boundary P S.solid]
    exact edge_subset
  exact (S.identify.toIsEmb.on_image sub (S.seam_image P)).comp
    (S.solid.onto_image.restrict_image seam_subset_handle)

theorem overlap (P : AxisInputs) :
    S.t '' handle ∩ (sphere 4 \ S.t '' int4 handle) = S.t '' seam := by
  rw [← P.std.boundary,bd4,edge,S.solid.inj.image_sdiff_subset inside_subset]
  exact Set.ext fun _ => ⟨fun a => ⟨a.1,a.2.2⟩,
    fun a => ⟨a.1,S.solid.maps.image_subset a.1,a.2⟩⟩

theorem outside_axis (P : AxisInputs) : int4 (sphere 4 \ S.t '' int4 handle) =
    sphere 4 \ S.t '' handle := by
  ext x
  constructor
  · intro hx
    refine ⟨hx.1.1,fun he => ?_⟩
    have h := (axis_boundary P S.solid).ge ((S.overlap P).le ⟨he,hx.1⟩)
    exact h.2 hx
  · intro hx
    have a : x ∈ sphere 4 \ S.t '' int4 handle :=
      ⟨hx.1,fun h => hx.2 (image_mono inside_subset h)⟩
    by_contra h
    exact hx.2 ((S.overlap P).ge ((axis_boundary P S.solid).le ⟨a,h⟩)).1

include S in
theorem interior_pattern (P : AxisInputs) (i : ι) :
    D.u i '' cap ⊆ K.tube '' int4 cap := by
  have h : S.f '' int4 (sphere 4 \ S.t '' int4 handle) = K.tube '' int4 cap := by
    rw [int4,S.identify.image_inside 4,K.emb.onto_image.image_inside 4]
  rw [← S.tube_image i,← h,S.outside_axis P]
  exact image_mono (S.pattern P.shapes.capFace i)

include S in
theorem companion_inside (P : AxisInputs) : K.ext.pts ⊆ int4 D.X.pts := by
  rw [D.interior_eq P.shapes.capFace,K.extPts,S.round]
  exact sdiff_subset_sdiff_right (iUnion_subset (S.interior_pattern P))

include S in
theorem companion_open (P : AxisInputs) : K.ext.pts ⊆ D.O.pts :=
  (S.companion_inside P).trans (inside_subset.trans (D.exterior_open P.shapes.capFace))

theorem exterior_replace (P : AxisInputs) :
    IsDiff S.f (U.X.pts \ S.t '' int4 handle) (D.X.pts \ int4 K.ext.pts) := by
  rw [K.interior_eq P.shapes.capFace,S.round]
  have he : D.X.pts \ (sphere 4 \ K.tube '' cap) = (K.tube '' cap) ∩ D.X.pts := by
    ext x
    exact ⟨fun h => ⟨by_contra fun hn => h.2 ⟨D.exterior_sub h.1,hn⟩,h.1⟩,
      fun h => ⟨h.2,fun a => a.2 h.1⟩⟩
  rw [he]
  exact S.outside_X P.shapes.capFace

theorem exterior_cover :
    S.t '' handle ∪ (sphere 4 \ S.t '' int4 handle) = sphere 4 := by
  refine Subset.antisymm (union_subset S.solid.maps.image_subset sdiff_subset) ?_
  intro x hx
  by_cases h : x ∈ S.t '' int4 handle
  · exact Or.inl (image_mono inside_subset h)
  exact Or.inr ⟨hx,h⟩

end Satellite
end Brunnian
