module

public import Brunnian.Partner.Basic
public import Brunnian.Geometry.Restriction

/-!
# An annulus obtained by removing a product handle

The boundary and the induced isomorphism for an unremoved tube are
deduced from the outside theorem and relative openness, for any
pair of disjoint embedded handles.
-/

@[expose] public section
noncomputable section

namespace Brunnian

open Set Function

def leftAnnulus : Region := handle \ leftHole '' int4 handle
def rightAnnulus : Region := handle \ rightHole '' int4 handle

/-- The standard product and its fundamental group inclusion. -/
structure HandleFacts : Prop where
  model : ∃ H : Four, H.pts = handle
  compact : IsCompact handle
  boundary : bd4 handle = seam
  seamIso : ∀ {H : Four}, H.pts = handle → BoundaryIso H

/-- Invariance of domain at interior points of an equal-dimensional embedding. -/
def OpenInteriors : Prop :=
  ∀ {A X : Four} (f : V → V), IsEmb f A.pts X.pts →
    ∃ U, IsOpen U ∧ f '' int4 A.pts = X.pts ∩ U

/-- An annulus with the surviving handle parametrized by `g`.
Both boundaries and the surviving handle carry π₁ isomorphically. -/
structure AnnulusFacts (f g : V → V) (R : Region) : Prop where
  model : ∃ W : Four, W.pts = R
  compact : IsCompact R
  boundary : bd4 R = seam ∪ f '' seam
  main : IsEmb g handle (int4 R)
  iso : ∀ {H W : Four}, H.pts = handle → W.pts = R →
    ∀ i : Emb H W, i.f = g → Bijective i.π
  outer : ∀ {D : Body 3} {W : Four}, D.pts = seam → W.pts = R →
    ∀ i : Emb D W, i.f = id → Bijective i.π
  inner : ∀ {D : Body 3} {W : Four}, D.pts = seam → W.pts = R →
    ∀ i : Emb D W, i.f = f → Bijective i.π

namespace Partner

variable {n : ℕ} {A X R U : Region} {x : V} {f g : V → V}

theorem inside_neighborhood (hx : x ∈ inside n X) :
    ∃ U : Region, IsOpen U ∧ x ∈ U ∧ X ∩ U ⊆ inside n X := by
  obtain ⟨_, O, W, hO, hW, ho, d⟩ := hx
  exact ⟨O, hO, ho, fun _ hy => ⟨hy.1, O, W, hO, hW, hy.2, d⟩⟩

/-- Restricting to a subset that agrees on a neighborhood preserves
interior chart points. -/
theorem inside_of_agree (hx : x ∈ inside n X) (hU : IsOpen U) (hu : x ∈ U)
    (he : R ∩ U = X ∩ U) : x ∈ inside n R := by
  obtain ⟨hxX, O, W, hO, hW, ho, k, d⟩ := hx
  have hxR : x ∈ R ∩ U := he.symm ▸ (show x ∈ X ∩ U from ⟨hxX, hu⟩)
  obtain ⟨l, dl, hl, _⟩ := d.inverse_exists
  obtain ⟨V', hv, eq⟩ := continuousOn_iff'.mp dl.smooth.continuousOn U hU
  have hdom : R ∩ (U ∩ O) = U ∩ (X ∩ O) := by
    rw [← inter_assoc, he, inter_comm X, inter_assoc]
  have htar : plane n ∩ (V' ∩ W) = l ⁻¹' U ∩ (plane n ∩ W) := by
    rw [eq]
    exact inter_left_comm _ _ _
  have hm : l '' (plane n ∩ (V' ∩ W)) = R ∩ (U ∩ O) := by
    rw [hdom, htar, inter_comm, image_inter_preimage, dl.image, inter_comm]
  exact ⟨hxR.1, U ∩ O, V' ∩ W, hU.inter hO, hv.inter hW, ⟨hu, ho⟩,
    Diffeomorphic.symm ⟨l, dl.toIsEmb.on_image
      (inter_subset_inter_right _ inter_subset_right) hm⟩⟩

theorem outside_inside {A W X : Four} (i : Emb A X) (hc : A.Compact)
    (hW : W.pts = X.pts \ i.f '' int4 A.pts)
    (hint : int4 W.pts ⊆ int4 X.pts \ i.f '' A.pts) :
    int4 W.pts = int4 X.pts \ i.f '' A.pts := by
  refine hint.antisymm ?_
  rintro x ⟨hx, hn⟩
  have hU := (hc.image_of_continuousOn i.emb.smooth.continuousOn).isClosed.isOpen_compl
  apply inside_of_agree hx hU hn
  rw [hW]
  exact Set.ext fun z => ⟨fun h => ⟨h.1.1, h.2⟩,
    fun h => ⟨⟨h.1, fun p => h.2 (image_mono inside_subset p)⟩, h.2⟩⟩

theorem outside_boundary {A W X : Four} (i : Emb A X)
    (hi : MapsTo i.f A.pts (int4 X.pts)) (hc : A.Compact)
    (hW : W.pts = X.pts \ i.f '' int4 A.pts)
    (hint : int4 W.pts ⊆ int4 X.pts \ i.f '' A.pts) :
    bd4 W.pts = bd4 X.pts ∪ i.f '' bd4 A.pts := by
  have eq := outside_inside i hc hW hint
  change W.pts \ int4 W.pts = _
  rw [eq, hW]
  ext z
  constructor
  · rintro ⟨⟨hx, hn⟩, hy⟩
    by_cases hmem : z ∈ i.f '' A.pts
    · obtain ⟨x, hx', rfl⟩ := hmem
      exact Or.inr ⟨x, ⟨hx', fun h => hn ⟨x, h, rfl⟩⟩, rfl⟩
    · exact Or.inl ⟨hx, fun h => hy ⟨h, hmem⟩⟩
  · rintro (h | h)
    · exact ⟨outside_bd_subset i hi h, fun p => h.2 p.1⟩
    · exact ⟨image_bd_subset i h, fun p => p.2 (image_mono edge_subset h)⟩

theorem outside_compact (io : OpenInteriors) {A X : Four} (i : Emb A X) (hc : X.Compact) :
    IsCompact (X.pts \ i.f '' int4 A.pts) := by
  obtain ⟨U, hu, he⟩ := io i.f i.emb
  have eq : X.pts \ i.f '' int4 A.pts = X.pts \ U := by
    rw [he]
    ext x
    exact ⟨fun h => ⟨h.1, fun hx => h.2 ⟨h.1, hx⟩⟩,
      fun h => ⟨h.1, fun hx => h.2 hx.2⟩⟩
  rw [eq]
  exact IsCompact.diff hc hu

/-- Transport the underlying pointed model to an actual image. -/
theorem model_image {X : Body n} (hf : IsDiff f X.pts R) :
    ∃ Y : Body n, Y.pts = R :=
  ⟨{ pts := R, base := hf.homeo X.base, pc := hf.homeo.pathConnectedSpace,
     manifold := hf.manifoldDim X.manifold }, rfl⟩

end Partner
end Brunnian

