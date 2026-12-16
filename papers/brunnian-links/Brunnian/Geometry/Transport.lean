module

public import Brunnian.Geometry.Isotopy

/-! # Transporting a relative ambient motion across a diffeomorphism -/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function
open scoped ContDiff

variable {s : Bool} {X R Y S : Region} {f g : V → V}

def timeLift (f : V → V) (z : ℝ × V) : ℝ × V := (z.1, f z.2)

theorem timeLift_smooth (h : SmoothOn f X) : SmoothOn (timeLift f) (TrackSpace X) := by
  intro z hz
  obtain ⟨U,hu,hzu,k,hk,he⟩ := h z.2 hz.2
  refine ⟨Prod.snd ⁻¹' U, hu.preimage continuous_snd, hzu, timeLift k, ?_, ?_⟩
  · exact contDiffOn_fst.prodMk
      (hk.comp contDiffOn_snd (show MapsTo Prod.snd (Prod.snd ⁻¹' U : Set (ℝ × V)) U from
        fun _ hx => hx))
  · exact fun _ hz => Prod.ext rfl (he ⟨hz.1.2,hz.2⟩)

theorem timeLift_maps (h : MapsTo f X Y) : MapsTo (timeLift f) (TrackSpace X) (TrackSpace Y) :=
  fun _ hz => ⟨hz.1,h hz.2⟩

theorem timeLift_inverse (h : LeftInvOn g f X) :
    LeftInvOn (timeLift g) (timeLift f) (TrackSpace X) :=
  fun _ hz => Prod.ext rfl (h hz.2)

theorem TrackMap.transport {F : ℝ × V → ℝ × V} (h : TrackMap s X F)
    (hf : IsDiff f X Y) (hg : IsDiff g Y X) :
    TrackMap s Y (timeLift f ∘ F ∘ timeLift g) := by
  have h1 := timeLift_maps hg.maps
  have h2 := h.maps.comp h1
  have f' := timeLift_smooth hf.smooth
  have g' := timeLift_smooth hg.smooth
  exact ⟨(timeLift_maps hf.maps).comp h2, fun _ hz => h.level _ (h1 hz),
    f'.continuousOn.comp (h.continuous.comp g'.continuousOn h1) h2,
    fun hs => f'.comp ((h.smooth hs).comp g' h1) h2⟩

theorem Motion.transport (H : Motion s X R) (hf : IsDiff f X Y)
    (hr : R ⊆ X) (he : f '' R = S) :
    ∃ J : Motion s Y S, EqOn (J.last ∘ f) (f ∘ H.last) X := by
  obtain ⟨g,hg,hl,hri⟩ := hf.inverse_exists
  refine ⟨⟨_,_,H.forward.transport hf hg,H.backward.transport hf hg,?_,?_,?_,?_⟩,?_⟩
  · intro z hz
    have hgz := timeLift_maps hg.maps hz
    simp only [comp_apply, timeLift_inverse hl (H.forward.maps hgz), H.left hgz,
      timeLift_inverse hri hz]
  · intro z hz
    have hgz := timeLift_maps hg.maps hz
    simp only [comp_apply, timeLift_inverse hl (H.backward.maps hgz), H.right hgz,
      timeLift_inverse hri hz]
  · intro y hy
    change timeLift f (H.F (0,g y)) = _
    rw [H.start _ (hg.maps hy)]
    exact Prod.ext rfl (hri hy)
  · intro t ht y hy
    obtain ⟨x,hx,rfl⟩ := he.ge hy
    change timeLift f (H.F (t,g (f x))) = _
    rw [hl (hr hx), H.fixed t ht x hx]
    rfl
  · intro x hx
    change f (H.F (1,g (f x))).2 = f (H.F (1,x)).2
    rw [hl hx]

theorem Isotopic.transport {ι : Type} {L K : ι → Region} (h : Isotopic s X R L K)
    (hf : IsDiff f X Y) (hr : R ⊆ X) (he : f '' R = S) (hl : ∀ i, L i ⊆ X) :
    Isotopic s Y S (fun i => f '' L i) (fun i => f '' K i) := by
  obtain ⟨H,hH⟩ := h
  obtain ⟨J,hJ⟩ := H.transport hf hr he
  refine ⟨J,fun i => ?_⟩
  change J.last '' (f '' L i) = f '' K i
  rw [← image_comp, image_congr (hJ.mono (hl i)), image_comp, hH]

end Brunnian

