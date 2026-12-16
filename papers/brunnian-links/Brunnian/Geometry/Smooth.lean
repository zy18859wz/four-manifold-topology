module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Smooth maps on subsets

We use the embedded model of finite-dimensional manifolds. Smoothness means
local extendibility to a smooth map on an open set in Euclidean space, including
at boundary points. A smooth embedding has a smooth inverse on its image in
this same sense. The definitions work for pieces of different dimensions and
for faces before rounding. All maps have arbitrary values outside their domains.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function Filter Topology
open scoped ContDiff

section Local
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A smooth function germ along a subset. -/
def SmoothOn (f : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
    ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧ EqOn f g (s ∩ U)

namespace SmoothOn
variable {s s' : Set E} {t : Set F} {f f' : E → F} {g : F → G}

theorem of_contDiff (hf : ContDiff ℝ ∞ f) : SmoothOn f s :=
  fun _ _ => ⟨univ, isOpen_univ, trivial, f, hf.contDiffOn, fun _ _ => rfl⟩

theorem id (s : Set E) : SmoothOn (@id E) s := of_contDiff contDiff_id

theorem continuousOn (hf : SmoothOn f s) : ContinuousOn f s := by
  intro x hx
  obtain ⟨U, hu, hxU, k, hk, he⟩ := hf x hx
  refine (hk.continuousOn.continuousAt (hu.mem_nhds hxU)).continuousWithinAt.congr_of_eventuallyEq
    ?_ (he ⟨hx, hxU⟩)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hxU)]
    with y hy hyU using he ⟨hy, hyU⟩

theorem mono (hf : SmoothOn f s) (h : s' ⊆ s) : SmoothOn f s' := by
  intro x hx
  obtain ⟨U, hU, hxU, k, hk, he⟩ := hf x (h hx)
  exact ⟨U, hU, hxU, k, hk, fun _ h' => he ⟨h h'.1, h'.2⟩⟩

theorem congr (hf : SmoothOn f s) (h : EqOn f' f s) : SmoothOn f' s := by
  intro x hx
  obtain ⟨U, hU, hxU, k, hk, he⟩ := hf x hx
  exact ⟨U, hU, hxU, k, hk, (h.mono inter_subset_left).trans he⟩

theorem comp (hg : SmoothOn g t) (hf : SmoothOn f s) (hm : MapsTo f s t) :
    SmoothOn (g ∘ f) s := by
  intro x hx
  obtain ⟨U, hU, hxU, k, hk, he⟩ := hf x hx
  obtain ⟨W, hW, hxW, l, hl, hd⟩ := hg (f x) (hm hx)
  have hfx : f x = k x := he ⟨hx, hxU⟩
  refine ⟨U ∩ k ⁻¹' W, hk.continuousOn.isOpen_inter_preimage hU hW,
    ⟨hxU, show k x ∈ W by rw [← hfx]; exact hxW⟩, l ∘ k, hl.comp_inter hk, ?_⟩
  rintro y ⟨hy, hyU, hyW⟩
  have e : f y = k y := he ⟨hy, hyU⟩
  exact (hd ⟨hm hy, show f y ∈ W by rw [e]; exact hyW⟩).trans (congrArg l e)

theorem of_local (h : ∀ x ∈ s, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ SmoothOn f (s ∩ U)) :
    SmoothOn f s := by
  intro x hx
  obtain ⟨U, hU, hxU, hh⟩ := h x hx
  obtain ⟨W, hW, hxW, k, hk, he⟩ := hh x ⟨hx,hxU⟩
  exact ⟨U ∩ W, hU.inter hW, ⟨hxU, hxW⟩, k, hk.mono inter_subset_right,
    fun _ hy => he ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩⟩

end SmoothOn
end Local

/-- A fixed ambient Euclidean space for the pieces in dimensions at most four.
Only the smooth structures on the subsets matter. -/
abbrev V := Fin 10 → ℝ
abbrev Region := Set V

/-- Smooth embedding, with domain and allowed target specified as subsets.
The local smooth extension of the inverse rules out singular parametrizations. -/
structure IsEmb (f : V → V) (X Y : Region) : Prop where
  maps : MapsTo f X Y
  smooth : SmoothOn f X
  inverse : ∃ g : V → V, LeftInvOn g f X ∧ SmoothOn g (f '' X)

/-- A diffeomorphism onto the full specified target. -/
structure IsDiff (f : V → V) (X Y : Region) : Prop extends IsEmb f X Y where
  onto : SurjOn f X Y

def Diffeomorphic (X Y : Region) : Prop := ∃ f, IsDiff f X Y
def Homeomorphic (X Y : Region) : Prop := Nonempty (X ≃ₜ Y)

variable {X Y Z X' Y' : Region} {f g : V → V}

namespace IsEmb

theorem id (X : Region) : IsEmb _root_.id X X :=
  ⟨fun _ h => h, .id X, _root_.id, fun _ _ => rfl, .id _⟩

theorem incl (h : X ⊆ Y) : IsEmb _root_.id X Y :=
  ⟨h, .id X, _root_.id, fun _ _ => rfl, .id _⟩

theorem inj (h : IsEmb f X Y) : InjOn f X :=
  h.inverse.choose_spec.1.injOn

theorem restrict (h : IsEmb f X Y) (hx : X' ⊆ X) (hy : MapsTo f X' Y') :
    IsEmb f X' Y' := by
  obtain ⟨k, hl, hk⟩ := h.inverse
  exact ⟨hy, h.smooth.mono hx, k, fun _ ha => hl (hx ha), hk.mono (image_mono hx)⟩

theorem onto_image (h : IsEmb f X Y) : IsDiff f X (f '' X) :=
  ⟨h.restrict Subset.rfl (mapsTo_image _ _), Subset.rfl⟩

theorem comp (hg : IsEmb g Y Z) (hf : IsEmb f X Y) : IsEmb (g ∘ f) X Z := by
  obtain ⟨u, hu, su⟩ := hf.inverse
  obtain ⟨v, hv, sv⟩ := hg.inverse
  refine ⟨hg.maps.comp hf.maps, hg.smooth.comp hf.smooth hf.maps, u ∘ v, ?_, ?_⟩
  · intro x hx
    exact (congrArg u (hv (hf.maps hx))).trans (hu hx)
  · have hsub : (g ∘ f) '' X ⊆ g '' Y := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨f x, hf.maps hx, rfl⟩
    apply su.comp (sv.mono hsub)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (hv (hf.maps hx)).symm⟩

/-- The actual continuous map between the subspaces. -/
def map (h : IsEmb f X Y) : C(X, Y) :=
  ⟨h.maps.restrict f X Y, h.smooth.continuousOn.domRestrict.subtype_mk _⟩

@[simp] theorem map_val (h : IsEmb f X Y) (x : X) : (h.map x).val = f x := rfl

end IsEmb

namespace IsDiff

theorem id (X : Region) : IsDiff _root_.id X X :=
  ⟨.id X, fun x hx => ⟨x, hx, rfl⟩⟩

theorem image (h : IsDiff f X Y) : f '' X = Y := Subset.antisymm h.maps.image_subset h.onto

theorem comp (hg : IsDiff g Y Z) (hf : IsDiff f X Y) : IsDiff (g ∘ f) X Z :=
  ⟨hg.toIsEmb.comp hf.toIsEmb, hg.onto.comp hf.onto⟩

theorem inverse_exists (h : IsDiff f X Y) :
    ∃ g : V → V, IsDiff g Y X ∧ LeftInvOn g f X ∧ LeftInvOn f g Y := by
  obtain ⟨g, hl, hs⟩ := h.inverse
  rw [h.image] at hs
  have hm : MapsTo g Y X := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := h.onto hy
    rwa [hl hx]
  have hr : LeftInvOn f g Y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := h.onto hy
    exact congrArg f (hl hx)
  exact ⟨g, ⟨⟨hm, hs, f, hr, h.smooth.mono hm.image_subset⟩,
    fun x hx => ⟨f x, h.maps hx, hl hx⟩⟩, hl, hr⟩

def homeo (h : IsDiff f X Y) : X ≃ₜ Y := by
  let g := h.inverse_exists.choose
  have hg : IsDiff g Y X := h.inverse_exists.choose_spec.1
  exact ⟨⟨h.map, hg.map, fun x => Subtype.ext (h.inverse_exists.choose_spec.2.1 x.property),
    fun y => Subtype.ext (h.inverse_exists.choose_spec.2.2 y.property)⟩,
    h.map.continuous, hg.map.continuous⟩

@[simp] theorem homeo_val (h : IsDiff f X Y) (x : X) : (h.homeo x).val = f x := rfl

theorem restrict_image (h : IsDiff f X Y) (hs : X' ⊆ X) :
    IsDiff f X' (f '' X') :=
  (h.toIsEmb.restrict hs (mapsTo_image _ _)).onto_image

end IsDiff

namespace Diffeomorphic
@[refl] theorem refl (X : Region) : Diffeomorphic X X := ⟨id, .id X⟩

@[symm] theorem symm (h : Diffeomorphic X Y) : Diffeomorphic Y X := by
  obtain ⟨_, hf⟩ := h
  exact ⟨_, hf.inverse_exists.choose_spec.1⟩

@[trans] theorem trans (h : Diffeomorphic X Y) (k : Diffeomorphic Y Z) : Diffeomorphic X Z := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  exact ⟨g ∘ f, hg.comp hf⟩

theorem homeomorphic (h : Diffeomorphic X Y) : Homeomorphic X Y := by
  obtain ⟨_, hf⟩ := h
  exact ⟨hf.homeo⟩
end Diffeomorphic

end Brunnian
