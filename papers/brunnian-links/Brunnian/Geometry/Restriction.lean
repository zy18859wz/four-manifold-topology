module

public import Brunnian.Geometry.Models

/-! # Transporting charts, boundaries and complements -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

variable {X Y S T P : Region} {f g : V → V} {x : V}

theorem IsEmb.on_image (h : IsEmb f X Y) (hS : S ⊆ X) (he : f '' S = T) : IsDiff f S T :=
  he ▸ (h.restrict hS (mapsTo_image _ _)).onto_image

theorem IsEmb.congr (h : IsEmb f X Y) (he : EqOn g f X) : IsEmb g X Y := by
  obtain ⟨k, hk, hs⟩ := h.inverse
  have e : g '' X = f '' X := image_congr he
  exact ⟨fun _ hx => (he hx).symm ▸ h.maps hx, h.smooth.congr he, k,
    fun _ hx => (congrArg k (he hx)).trans (hk hx), e.symm ▸ hs⟩

theorem IsDiff.congr (h : IsDiff f X Y) (he : EqOn g f X) : IsDiff g X Y :=
  (h.toIsEmb.congr he).on_image Subset.rfl ((image_congr he).trans h.image)

theorem IsDiff.sdiff (h : IsDiff f X Y) (hS : S ⊆ X) (he : f '' S = T) :
    IsDiff f (X \ S) (Y \ T) := by
  apply h.toIsEmb.on_image sdiff_subset
  rw [h.inj.image_sdiff_subset hS, he, h.image]

theorem IsDiff.modeledAt (h : IsDiff f X Y) (hx : x ∈ X) (hy : ModeledAt Y P (f x)) :
    ModeledAt X P x := by
  obtain ⟨U, W, hU, hW, hxU, he⟩ := hy
  obtain ⟨O, hO, ho⟩ := continuousOn_iff'.mp h.smooth.continuousOn U hU
  have eq : X ∩ O = X ∩ f ⁻¹' U := by rw [inter_comm, ← ho, inter_comm]
  have hn : x ∈ X ∩ O := eq.symm ▸ (show x ∈ X ∩ f ⁻¹' U from ⟨hx, hxU⟩)
  have hm : f '' (X ∩ O) = Y ∩ U := by rw [eq, image_inter_preimage, h.image]
  exact ⟨O, W, hO, hW, hn.2, Diffeomorphic.trans
    ⟨f, h.toIsEmb.on_image inter_subset_left hm⟩ he⟩

theorem IsDiff.modeledAt_iff (h : IsDiff f X Y) (hx : x ∈ X) :
    ModeledAt X P x ↔ ModeledAt Y P (f x) := by
  obtain ⟨g, hg, hl, _⟩ := h.inverse_exists
  exact ⟨fun hm => hg.modeledAt (h.maps hx) ((hl hx).symm ▸ hm), h.modeledAt hx⟩

theorem IsDiff.manifoldDim {n : ℕ} (h : IsDiff f X Y) (hx : ManifoldDim n X) :
    ManifoldDim n Y := by
  refine ⟨hx.1, hx.2.1, fun y hy => ?_⟩
  obtain ⟨x, hx', rfl⟩ := h.onto hy
  exact (h.modeledAt_iff hx').mp (hx.2.2 x hx')

theorem IsDiff.image_inside (h : IsDiff f X Y) (n : ℕ) : f '' inside n X = inside n Y := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨h.maps hx.1, (h.modeledAt_iff hx.1).mp hx.2⟩
  · intro hy
    obtain ⟨x,hx,rfl⟩ := h.onto hy.1
    exact ⟨x, ⟨hx, h.modeledAt hx hy.2⟩, rfl⟩

theorem IsDiff.image_edge (h : IsDiff f X Y) (n : ℕ) : f '' edge n X = edge n Y := by
  unfold edge
  rw [h.inj.image_sdiff_subset inside_subset, h.image, h.image_inside]

theorem IsDiff.on_inside (h : IsDiff f X Y) (n : ℕ) : IsDiff f (inside n X) (inside n Y) :=
  h.toIsEmb.on_image inside_subset (h.image_inside n)

theorem IsDiff.on_edge (h : IsDiff f X Y) (n : ℕ) : IsDiff f (edge n X) (edge n Y) :=
  h.toIsEmb.on_image edge_subset (h.image_edge n)

theorem Diffeomorphic.inside (h : Diffeomorphic X Y) (n : ℕ) :
    Diffeomorphic (Brunnian.inside n X) (Brunnian.inside n Y) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f, hf.on_inside n⟩

theorem Diffeomorphic.edge (h : Diffeomorphic X Y) (n : ℕ) :
    Diffeomorphic (Brunnian.edge n X) (Brunnian.edge n Y) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f, hf.on_edge n⟩

theorem Body.int_eq_of_closed {n : ℕ} {X : Body n} (h : X.Closed) :
    inside n X.pts = X.pts := by
  simpa only [h.2, union_empty] using inside_union_edge n X.pts

end Brunnian
