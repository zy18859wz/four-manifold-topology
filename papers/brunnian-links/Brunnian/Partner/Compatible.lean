module

public import Brunnian.Partner.Engulf
public import Brunnian.Partner.Extend

/-!
# Compatible parametrizations for nested handles

We first move images by tube uniqueness, then correct the map of the
inner handle by extending its precise reparametrization.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function

variable {H A : Four} {r : ℝ}

/-- An inner handle inducing a π₁-isomorphism can be made concentric
with full control of its parametrization. -/
theorem match_small (std : HandleFacts) (tube : TubeIsotopy) (glue : SmoothGluing)
    (model : H.pts = handle) (hr : 0 < r) (hr' : r < 1)
    (v : Emb H H) (hv : MapsTo v.f H.pts (int4 H.pts)) (bv : Bijective v.π) :
    ∃ F, IsDiff F H.pts H.pts ∧ EqOn (F ∘ dilate r) v.f H.pts := by
  have hw : IsEmb (dilate r) H.pts (int4 H.pts) := by
    rw [model]
    exact fiberBall_inside std hr (by rw [abs_zero, zero_add]; exact hr')
  let w := Emb.ofMap H H (emb_region hw)
  have bw : Bijective w.π := fiberBall_iso model w (r := r) (c := 0) rfl hr.le
    (by rw [abs_zero, zero_add]; exact hr'.le)
  obtain ⟨g, hg, _, hi⟩ := move_handle tube model w v hw.maps hv bw bv
  have ht : IsDiff (g ∘ dilate r) H.pts (v.f '' H.pts) :=
    (hg.toIsEmb.comp w.emb).on_image Subset.rfl (by rw [image_comp]; exact hi)
  obtain ⟨q, hq, _, hright⟩ := ht.inverse_exists
  have hδ := hq.comp v.emb.onto_image
  rw [model] at hδ
  obtain ⟨p, hp, he⟩ := extend_concentric std glue model hr hr' hδ
  rw [← model] at hp he
  refine ⟨g ∘ p, hg.comp hp, ?_⟩
  intro x hx
  exact (congrArg g (he hx)).trans (hright (mem_image_of_mem v.f hx))

/-- A parametrized handle in the interior of A inducing a π₁-isomorphism. -/
structure Stage (H A : Four) where
  map : Emb H A
  interior : MapsTo map.f H.pts (int4 A.pts)
  iso : Bijective map.π

/-- Enlarge a parametrized stage to contain a further compact set. -/
theorem grow (std : HandleFacts) (tube : TubeIsotopy) (glue : SmoothGluing)
    (model : H.pts = handle) (cof : CofinalHandles H A) (hr : 0 < r) (hr' : r < 1)
    (a : Stage H A) {C : Region} (hc : IsCompact C) (hc' : C ⊆ int4 A.pts) :
    ∃ b : Stage H A, C ⊆ b.map.f '' int4 H.pts ∧
      EqOn (b.map.f ∘ dilate r) a.map.f H.pts := by
  have hc'' := (handle_compact std model).image_of_continuousOn a.map.emb.smooth.continuousOn
  obtain ⟨j, hj, bj, sub⟩ := cof _ (hc.union hc'') (union_subset hc' a.interior.image_subset)
  have hsub : a.map.f '' H.pts ⊆ j.f '' int4 H.pts := subset_union_right.trans sub
  obtain ⟨u, hu, hl, hri⟩ := j.emb.onto_image.inverse_exists
  have h : IsEmb a.map.f H.pts (j.f '' H.pts) := a.map.emb.restrict Subset.rfl
    (mapsTo_iff_image_subset.mpr (hsub.trans (image_mono inside_subset)))
  let v := Emb.ofMap H H (hu.toIsEmb.comp h)
  have hv : MapsTo v.f H.pts (int4 H.pts) := by
    intro x hx
    obtain ⟨y, hy, e⟩ := hsub (mem_image_of_mem a.map.f hx)
    change u (a.map.f x) ∈ _
    rw [← e, hl (inside_subset hy)]
    exact hy
  have eq : EqOn (j.f ∘ v.f) a.map.f H.pts := fun _ hx => hri (h.maps hx)
  have bv : Bijective v.π := iso_before j v bj (same_iso a.map (j.comp v) eq.symm a.iso)
  obtain ⟨F, hF, hEq⟩ := match_small std tube glue model hr hr' v hv bv
  let t := Emb.ofMap H H hF.toIsEmb
  refine ⟨⟨j.comp t, hj.comp hF.maps, iso_comp j t bj (t.bijective hF)⟩, ?_, ?_⟩
  · change C ⊆ (j.f ∘ F) '' int4 H.pts
    rw [image_comp, hF.image_inside]
    exact subset_union_left.trans sub
  · exact fun _ hx => (congrArg j.f (hEq hx)).trans (eq hx)

end Brunnian.Partner

