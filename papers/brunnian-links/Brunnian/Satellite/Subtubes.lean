module

public import Brunnian.Links.FixedMeridian
public import Brunnian.Satellite.Construction

/-!
# Restricting a satellite presentation to arbitrary inner tube charts

The coordinates are allowed to change on the zero sections. Only the
underlying component images must stay fixed. We keep the axis and the
map from its exterior to the companion tube unchanged.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

variable {ι : Type} [Finite ι] {M : Four} {K : Tubed M} {U D : LinkData ι}
    {w : FreeGroup ι}

theorem Satellite.subtubes (S : Satellite K w U D) (T : TubularUniqueness cap belt)
    (P : LinkInputs) (face : bd4 cap = seam) {r : ι → V → V}
    (hr : ∀ i, IsEmb (r i) cap cap) (eb : ∀ i, r i '' belt = belt) :
    ∃ (U' D' : LinkData ι) (S' : Satellite K w U' D'), U'.L = U.L ∧ D'.L = D.L ∧
      S'.t = S.t ∧ S'.f = S.f ∧ ∀ i, D'.u i = D.u i ∘ r i := by
  have s (i : ι) : (U.u i ∘ r i) '' cap ⊆ U.u i '' cap := by
    rw [image_comp]
    exact image_mono (hr i).maps.image_subset
  have a : Tubes cap (sphere 4) (fun i => U.u i ∘ r i) :=
    ⟨fun i => (U.tubes.emb i).comp (hr i),fun i j h =>
      (U.tubes.disjoint h).mono (s i) (s j)⟩
  obtain ⟨U',e⟩ := link_of_tubes P a
  have hu : U'.L = U.L := by
    funext i
    rw [LinkData.L,e]
    exact (image_comp ..).trans (congrArg (image (U.u i)) (eb i))
  have ht : IsEmb S.t handle (int4 U'.X.pts) := by
    apply S.tube.restrict Subset.rfl
    rw [U'.interior_eq face,e]
    intro x hx
    have z := S.tube.maps hx
    rw [U.interior_eq face] at z
    exact ⟨z.1,fun h => z.2 (iUnion_mono s h)⟩
  obtain ⟨b,hb,bw⟩ := LinkData.transfer_axis T P face hu.symm S.basis S.axis ht
  have un : Spanned U'.L (sphere 4) := by rw [hu]; exact S.unlink
  obtain ⟨D',S',et,_,ef⟩ := satellite_from P face S.round un b hb ht bw S.identify
  have hd : D'.L = D.L := by
    funext i
    rw [← S'.component,ef,hu,S.component]
  refine ⟨U',D',S',hu,hd,et,ef,fun i => ?_⟩
  rw [S'.coordinates,ef,e,S.coordinates]
  rfl

theorem Satellite.replace_tube (S : Satellite K w U D) (T : TubularUniqueness cap belt)
    (P : LinkInputs) (face : bd4 cap = seam) {i : ι} {u : V → V}
    (hu : IsEmb u cap (int4 (sphere 4))) (e : u '' belt = D.L i)
    (s : u '' cap ⊆ D.u i '' cap) :
    ∃ (U' D' : LinkData ι) (_ : Satellite K w U' D'), D'.L = D.L ∧ EqOn (D'.u i) u cap := by
  classical
  obtain ⟨g,hg,hl,hr⟩ := (D.tubes.emb i).onto_image.inverse_exists
  have he : IsEmb (g ∘ u) cap cap :=
    hg.toIsEmb.comp (hu.restrict Subset.rfl (mapsTo_iff_image_subset.mpr s))
  have eb : (g ∘ u) '' belt = belt := by
    rw [image_comp,e]
    exact LeftInvOn.undo_image hl belt_subset_cap rfl
  let r (j : ι) : V → V := if j = i then g ∘ u else id
  have h₁ (j : ι) : IsEmb (r j) cap cap := by
    unfold r
    split <;> first | exact he | exact .id _
  have h₂ (j : ι) : r j '' belt = belt := by
    unfold r
    split <;> first | exact eb | exact image_id _
  obtain ⟨U',D',S',_,ed,_,_,c⟩ := S.subtubes T P face h₁ h₂
  refine ⟨U',D',S',ed,?_⟩
  rw [c,show r i = g ∘ u by simp [r]]
  exact fun x hx => hr (s ⟨x,hx,rfl⟩)

end Brunnian
