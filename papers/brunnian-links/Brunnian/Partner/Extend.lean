module

public import Brunnian.Partner.Radial

/-! # Extending a parametrization over the product annulus -/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function

def direction (x : V) := dilate (rad x)⁻¹ x

/-- The same boundary map in every radial slice. -/
def radialAction (δ : V → V) (x : V) := dilate (rad x) (δ (direction x))

variable {r : ℝ} {δ ε : V → V} {x : V}

theorem direction_maps (std : HandleFacts) (hr : 0 < r) :
    MapsTo direction (band r) seam := by
  intro x hx
  obtain ⟨hc, hl, _⟩ := (band_iff std hr).mp hx
  have hp := hr.trans_le hl
  refine seam_iff.mpr ⟨dilate_cylinder _ hc, ?_⟩
  rw [direction, rad_dilate (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne']

theorem action_dilate (δ : V → V) (hr : 0 < r) (hx : x ∈ seam) :
    radialAction δ (dilate r x) = dilate r (δ x) := by
  rw [radialAction, direction, rad_dilate hr.le, (seam_iff.mp hx).2, mul_one,
    inv_dilate hr.ne']

theorem action_maps (std : HandleFacts) (hr : 0 < r) (hδ : IsDiff δ seam seam) :
    MapsTo (radialAction δ) (band r) (band r) := by
  intro x hx
  obtain ⟨_, hl, hu⟩ := (band_iff std hr).mp hx
  obtain ⟨hc, he⟩ := seam_iff.mp (hδ.maps (direction_maps std hr hx))
  refine (band_iff std hr).mpr ⟨dilate_cylinder _ hc, ?_⟩
  rw [radialAction, rad_dilate (hr.trans_le hl).le, he, mul_one]
  exact ⟨hl, hu⟩

theorem action_smooth (std : HandleFacts) (hr : 0 < r) (hδ : IsDiff δ seam seam) :
    SmoothOn (radialAction δ) (band r) :=
  smooth_dilate (smooth_rad std hr) (hδ.smooth.comp
    (smooth_dilate (smooth_inv_rad std hr) (SmoothOn.id _)) (direction_maps std hr))

theorem action_inverse (std : HandleFacts) (hr : 0 < r) (hδ : IsDiff δ seam seam)
    (hl : LeftInvOn ε δ seam) :
    LeftInvOn (radialAction ε) (radialAction δ) (band r) := by
  intro x hx
  have hp := hr.trans_le ((band_iff std hr).mp hx).2.1
  have hd := direction_maps std hr hx
  change radialAction ε (dilate (rad x) (δ (direction x))) = _
  rw [action_dilate ε hp (hδ.maps hd), hl hd, direction, dilate_inv hp.ne']

theorem action_diff (std : HandleFacts) (hr : 0 < r) (hδ : IsDiff δ seam seam) :
    IsDiff (radialAction δ) (band r) (band r) := by
  obtain ⟨ε, hε, hl, hq⟩ := hδ.inverse_exists
  have hm := action_maps std hr hδ
  exact ⟨⟨hm, action_smooth std hr hδ, _, action_inverse std hr hδ hl,
    (action_smooth std hr hε).mono hm.image_subset⟩,
    fun _ hx => ⟨_, action_maps std hr hε hx, action_inverse std hr hε hq hx⟩⟩

/-- Extend the whole map of the smaller handle, preserving its parametrization
even on a neighborhood of its core. We smooth only on the outer side. -/
theorem extend_concentric (std : HandleFacts) (glue : SmoothGluing)
    {H : Four} (model : H.pts = handle) (hr : 0 < r) (hr' : r < 1)
    (hd : IsDiff δ handle handle) :
    ∃ F, IsDiff F handle handle ∧ EqOn (F ∘ dilate r) (dilate r ∘ δ) handle := by
  have hi : IsEmb (dilate r) H.pts (int4 H.pts) := by
    rw [model]
    exact fiberBall_inside std hr (by rw [abs_zero, zero_add]; exact hr')
  let i := Emb.ofMap H H (emb_region hi)
  have he : i.f = dilate r := rfl
  have hc : H.Compact := by unfold Body.Compact; rw [model]; exact std.compact
  have hk : IsEmb (dilate r ∘ δ) H.pts (int4 H.pts) := by
    apply hi.comp
    rw [model]
    exact hd.toIsEmb
  have hd' : IsDiff δ seam seam := by rw [← std.boundary]; exact hd.on_edge 4
  have hb : H.pts \ i.f '' int4 H.pts = band r := by rw [he, model]; rfl
  have ha := action_diff std hr hd'
  have hw : IsEmb (radialAction δ) (H.pts \ i.f '' int4 H.pts) H.pts := by
    rw [hb, model]
    exact emb_target ha.toIsEmb sdiff_subset
  have dis : Disjoint (radialAction δ '' (H.pts \ i.f '' int4 H.pts))
      ((dilate r ∘ δ) '' int4 H.pts) := by
    rw [hb, ha.image, model, image_comp, hd.image_inside]
    exact disjoint_sdiff_left
  have eq : ∀ x ∈ bd4 H.pts, radialAction δ (i.f x) = (dilate r ∘ δ) x := by
    rw [model, std.boundary, he]
    exact fun _ hx => action_dilate δ hr hx
  obtain ⟨F, hf, inner, _, image⟩ := apply_gluing glue i hc hc hi.maps hk hw dis eq
  rw [hb, ha.image, model, image_comp, hd.image] at image
  rw [model] at hf inner
  refine ⟨F, hf.on_image Subset.rfl ?_, inner⟩
  rw [image]
  ext x
  constructor
  · rintro (h | h)
    · exact h.1
    · rw [model] at hi
      exact (emb_region hi).maps.image_subset h
  · intro hx
    by_cases h : x ∈ dilate r '' int4 handle
    · exact Or.inr (image_mono inside_subset h)
    · exact Or.inl ⟨hx, h⟩

end Brunnian.Partner

