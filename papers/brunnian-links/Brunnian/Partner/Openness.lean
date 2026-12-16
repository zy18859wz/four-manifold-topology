module

public import Brunnian.Partner.OpenImage

/-!
# Interior points under embeddings of equal dimension

In the target chart the image lies in a coordinate subspace. An interior
point of the image therefore has a neighborhood *in the whole subspace*,
even if the target chart originally used a half-space. Pulling back yields
both the relative openness of the interior image and its containment in
the target interior.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function

variable {X Y P U W : Region} {f : V → V} {n : ℕ} {x : V}

namespace Partner

theorem plane_local (sub : X ⊆ plane n) (hx : x ∈ inside n X) :
    ∃ W : Region, IsOpen W ∧ x ∈ W ∧ plane n ∩ W ⊆ X := by
  obtain ⟨hx,O,U,_,hu,hxO,f,hf⟩ := hx
  obtain ⟨g,hg,_⟩ := hf.inverse_exists
  have h : IsEmb g (plane n ∩ U) (plane n) := hg.toIsEmb.restrict Subset.rfl
    (fun _ hn => sub (hg.maps hn).1)
  obtain ⟨W,hw,e⟩ := plane_open h hu
  rw [hg.image] at e
  have hx' : x ∈ plane n ∩ W := e.le ⟨hx,hxO⟩
  exact ⟨W,hw,hx'.2,e.ge.trans inter_subset_left⟩

theorem chart_neighborhood (sub : X ⊆ Y) (hx : x ∈ inside n X)
    (hy : ModeledAt Y P x) (hp : P ⊆ plane n) :
    ∃ U : Region, IsOpen U ∧ x ∈ U ∧ Y ∩ U = X ∩ U ∧ Y ∩ U ⊆ inside n X := by
  obtain ⟨A,B,ha,_,hxA,f,hf⟩ := hy
  have hm : x ∈ inside n (X ∩ A) := inside_of_agree hx ha hxA
    (by rw [inter_assoc,inter_self])
  have hxy : X ∩ A ⊆ Y ∩ A := inter_subset_inter_left A sub
  have he := hf.restrict_image hxy
  have hi := (he.image_inside n).le (mem_image_of_mem _ hm)
  have hs : f '' (X ∩ A) ⊆ plane n := by
    rintro _ ⟨z,hz,rfl⟩
    exact hp (hf.maps (hxy hz)).1
  obtain ⟨U,hu,hxU,ok⟩ := plane_local hs hi
  obtain ⟨W,hw,e⟩ := continuousOn_iff'.mp hf.smooth.continuousOn U hu
  have hxW : x ∈ W := (e.le ⟨hxU,sub hx.1,hxA⟩).1
  have sub' : Y ∩ (A ∩ W) ⊆ X := by
    rintro z ⟨hz,hzA,hzW⟩
    have hu' : f z ∈ U := (e.ge ⟨hzW,hz,hzA⟩).1
    obtain ⟨y,hy,ee⟩ := ok ⟨hp (hf.maps ⟨hz,hzA⟩).1,hu'⟩
    exact hf.inj (hxy hy) ⟨hz,hzA⟩ ee ▸ hy.1
  obtain ⟨_,O,T,ho,ht,hxO,d⟩ := hx
  refine ⟨(A ∩ W) ∩ O,(ha.inter hw).inter ho,⟨⟨hxA,hxW⟩,hxO⟩,?_,?_⟩
  · exact Subset.antisymm
      (fun _ h => ⟨sub' ⟨h.1,h.2.1⟩,h.2⟩) (fun _ h => ⟨sub h.1,h.2⟩)
  · exact fun _ h => ⟨sub' ⟨h.1,h.2.1⟩,O,T,ho,ht,h.2.2,d⟩

theorem local_inside (sub : X ⊆ Y) (hy : ManifoldDim n Y) (hx : x ∈ inside n X) :
    ∃ U : Region, IsOpen U ∧ x ∈ U ∧ Y ∩ U = X ∩ U ∧ Y ∩ U ⊆ inside n X :=
  chart_neighborhood sub hx (hy.2.2 x (sub hx.1)) (fun _ h => h.1)

theorem subset_inside (sub : X ⊆ Y) (hy : ManifoldDim n Y) : inside n X ⊆ inside n Y := by
  intro x hx
  obtain ⟨U,hu,hxU,e,_⟩ := local_inside sub hy hx
  exact inside_of_agree hx hu hxU e

theorem relative_inside (sub : X ⊆ Y) (hy : ManifoldDim n Y) :
    ∃ U : Region, IsOpen U ∧ inside n X = Y ∩ U := by
  let s := {U : Region | IsOpen U ∧ Y ∩ U ⊆ inside n X}
  refine ⟨⋃₀ s,isOpen_sUnion (fun _ h => h.1),?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨U,hu,hxU,_,inc⟩ := local_inside sub hy hx
    exact ⟨sub hx.1,mem_sUnion.mpr ⟨U,⟨hu,inc⟩,hxU⟩⟩
  · rintro ⟨hy,hx⟩
    obtain ⟨U,hu,hxU⟩ := mem_sUnion.mp hx
    exact hu.2 ⟨hy,hxU⟩

end Partner

theorem IsEmb.maps_inside (h : IsEmb f X Y) (hy : ManifoldDim n Y) :
    MapsTo f (inside n X) (inside n Y) :=
  mapsTo_iff_image_subset.mpr ((h.onto_image.image_inside n).le.trans
    (Partner.subset_inside h.maps.image_subset hy))

theorem IsEmb.open_inside (h : IsEmb f X Y) (hy : ManifoldDim n Y) :
    ∃ U : Region, IsOpen U ∧ f '' inside n X = Y ∩ U := by
  rw [h.onto_image.image_inside n]
  exact Partner.relative_inside h.maps.image_subset hy

theorem Emb.maps_inside {X Y : Body n} (i : Emb X Y) :
    MapsTo i.f (inside n X.pts) (inside n Y.pts) :=
  i.emb.maps_inside Y.manifold

theorem openInteriors : OpenInteriors := fun {_ X} _ h => h.open_inside X.manifold

/-- The image of a closed source is both open and closed in the connected
target. The target need not initially be assumed compact or boundaryless. -/
theorem IsEmb.diff_of_closed {X Y : Body n}
    (h : IsEmb f X.pts Y.pts) (hx : X.Closed) : IsDiff f X.pts Y.pts := by
  obtain ⟨U,hu,e⟩ := h.open_inside Y.manifold
  rw [Body.int_eq_of_closed hx] at e
  let S : Set Y.pts := Subtype.val ⁻¹' (f '' X.pts)
  have cl : IsClosed S :=
    (hx.1.image_of_continuousOn h.smooth.continuousOn).isClosed.preimage continuous_subtype_val
  have op : IsOpen S := by
    have se : S = Subtype.val ⁻¹' U := by
      ext y
      change y.val ∈ f '' X.pts ↔ y.val ∈ U
      rw [e,mem_inter_iff,and_iff_right y.property]
    rw [se]
    exact hu.preimage continuous_subtype_val
  have ne : S.Nonempty :=
    ⟨⟨f X.base,h.maps X.base.property⟩,mem_image_of_mem _ X.base.property⟩
  have all := (show IsClopen S from ⟨cl,op⟩).eq_univ ne
  exact ⟨h,fun y hy => (show (⟨y,hy⟩ : Y.pts) ∈ S by rw [all]; trivial)⟩

theorem Emb.diff_of_closed {X Y : Body n} (i : Emb X Y) (hx : X.Closed) :
    IsDiff i.f X.pts Y.pts :=
  i.emb.diff_of_closed hx

theorem Emb.bijective_of_closed {X Y : Body n} (i : Emb X Y) (hx : X.Closed) :
    Bijective i.π :=
  i.bijective (i.diff_of_closed hx)

end Brunnian
