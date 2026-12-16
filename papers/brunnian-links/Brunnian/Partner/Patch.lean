module

public import Brunnian.Partner.Basic

/-! # Extending an embedding by the identity across a common collar -/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function

variable {D E Y U : Region} {f g : V → V} {x : V}

theorem preimage_open_at (hf : ContinuousOn f E) (hx : x ∈ E) (hu : IsOpen U)
    (hfx : f x ∈ U) :
    ∃ O : Region, IsOpen O ∧ x ∈ O ∧ MapsTo f (E ∩ O) U := by
  obtain ⟨O, ho, he⟩ := continuousOn_iff'.mp hf U hu
  have hxO : x ∈ O ∩ E := by rw [← he]; exact ⟨hfx, hx⟩
  refine ⟨O, ho, hxO.1, ?_⟩
  intro y hy
  exact (he.ge (show y ∈ O ∩ E from ⟨hy.2, hy.1⟩)).1

theorem smooth_patch (hd : IsClosed D) (he : IsClosed E) (hf : SmoothOn f E)
    (hi : EqOn f id D) (h : ∀ x ∈ D ∩ E, ∃ U : Region, IsOpen U ∧ x ∈ U ∧ EqOn f id (E ∩ U)) :
    SmoothOn f (D ∪ E) := by
  apply SmoothOn.of_local
  intro x hx
  by_cases hxd : x ∈ D
  · by_cases hxe : x ∈ E
    · obtain ⟨U, hu, hxU, hU⟩ := h x ⟨hxd, hxe⟩
      refine ⟨U, hu, hxU, (SmoothOn.id _).congr ?_⟩
      rintro z ⟨hz | hz, hzu⟩
      · exact hi hz
      · exact hU ⟨hz, hzu⟩
    · refine ⟨Eᶜ, he.isOpen_compl, hxe, (SmoothOn.id _).congr ?_⟩
      intro z hz
      exact hi (hz.1.resolve_right hz.2)
  · refine ⟨Dᶜ, hd.isOpen_compl, hxd, hf.mono ?_⟩
    exact fun _ hz => hz.1.resolve_left hz.2

/-- Both directions are smooth at the join because the patch agrees with
the identity on a relative neighborhood of every common point. The
condition on the inverse image excludes any new intersection with D. -/
theorem patch_identity (hd : IsClosed D) (he : IsCompact E) (hf : IsEmb f E Y)
    (h : ∀ x ∈ D ∩ E, ∃ U : Region, IsOpen U ∧ x ∈ U ∧ EqOn f id (E ∩ U))
    (back : ∀ x ∈ E, f x ∈ D → x ∈ D) :
    ∃ F, IsDiff F (D ∪ E) (D ∪ f '' E) ∧ EqOn F id D ∧ EqOn F f E := by
  classical
  obtain ⟨g, hg, gl, gr⟩ := hf.onto_image.inverse_exists
  let F := D.piecewise id f
  let G := D.piecewise id g
  have hdF : EqOn F id D := by intro x hx; simp [F, hx]
  have hdG : EqOn G id D := by intro x hx; simp [G, hx]
  have hi : EqOn f id (D ∩ E) := by
    intro x hx
    obtain ⟨U, _, hxU, hU⟩ := h x hx
    exact hU ⟨hx.2, hxU⟩
  have heF : EqOn F f E := by
    intro x hx
    by_cases hx' : x ∈ D
    · exact (hdF hx').trans (hi ⟨hx', hx⟩).symm
    · simp [F, hx']
  have heG : EqOn G g (f '' E) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hx' : f x ∈ D
    · exact (hdG hx').trans ((hi ⟨back x hx hx', hx⟩).trans (gl hx).symm)
    · simp [G, hx']
  have him : F '' (D ∪ E) = D ∪ f '' E := by
    rw [image_union, image_congr hdF, image_congr heF, image_id]
  refine ⟨F, ?_, hdF, heF⟩
  refine ⟨⟨mapsTo_iff_image_subset.mpr him.le, ?_, G, ?_, ?_⟩, him.ge⟩
  · apply smooth_patch hd he.isClosed (hf.smooth.congr heF) hdF
    intro x hx
    obtain ⟨U, hu, hxU, hU⟩ := h x hx
    exact ⟨U, hu, hxU, (heF.mono inter_subset_left).trans hU⟩
  · rintro x (hx | hx)
    · rw [hdF hx, id_eq, hdG hx]; rfl
    · rw [heF hx, heG (mem_image_of_mem f hx), gl hx]
  · rw [him]
    apply smooth_patch hd (he.image_of_continuousOn hf.smooth.continuousOn).isClosed
      (hg.smooth.congr heG) hdG
    rintro _ ⟨hfx, ⟨x, hx, rfl⟩⟩
    obtain ⟨U, hu, hxU, hU⟩ := h x ⟨back x hx hfx, hx⟩
    obtain ⟨O, ho, hxo, hm⟩ := preimage_open_at hg.smooth.continuousOn
      (mem_image_of_mem f hx) hu (by rw [gl hx]; exact hxU)
    refine ⟨O, ho, hxo, ?_⟩
    intro z hz
    have hg' : f (g z) = g z := hU ⟨hg.maps hz.1, hm hz⟩
    exact (heG hz.1).trans (hg'.symm.trans (gr hz.1))

end Brunnian.Partner

