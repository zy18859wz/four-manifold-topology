module

public import Brunnian.Atlas.Coordinates

/-!
# Smoothness in charts is equivalent to local smooth extendibility

No compactness, openness or dimension requirement is placed on the
subset. In particular the result applies to the inverse on the image
of a map of positive codimension.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function Topology TopologicalSpace

namespace Realization
variable {n m : ℕ} {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas n E} {B : Atlas m F} (P : Realization A) (Q : Realization B)
    {s : Set E} {t : Set F} {f : E → F} {a : V → V}

theorem image_eq (h : ∀ x ∈ s, a (P.point x) = Q.point (f x)) :
    a '' (P.point '' s) = Q.point '' (f '' s) := by
  rw [← image_comp,← image_comp]
  exact image_congr (fun _ hx => h _ hx)

theorem smooth_of_express (hf : ∀ x ∈ s, a (P.point x) = Q.point (f x))
    (ha : SmoothOn a (P.point '' s)) : A.Smooth B f s := by
  refine ⟨Q.embedding.continuousOn_iff.mpr ?_,fun i j => ?_⟩
  · have h := ha.continuousOn.comp P.embedding.continuous.continuousOn
      (mapsTo_image P.point s)
    exact h.congr (fun _ hx => (hf _ hx).symm)
  obtain ⟨u,hu,eu⟩ := P.coordinates i
  obtain ⟨v,hv,ev⟩ := Q.coordinates j
  obtain ⟨w,hw,hl,_⟩ := hu.inverse_exists
  let R := A.overlap B f s i j
  have hR (x : E) (hx : x ∈ R) : w (A.coord i x) = P.point x := by
    rw [← eu _ hx.1.2,hl (mem_image_of_mem _ hx.1.2)]
  have hw' := hw.smooth.mono (show A.coord i '' R ⊆ Subtype.val '' (A.chart i).target by
    rintro _ ⟨x,hx,rfl⟩
    rw [← eu _ hx.1.2]
    exact hu.maps (mem_image_of_mem _ hx.1.2))
  have ha' := ha.comp hw' (by
    rintro _ ⟨x,hx,rfl⟩
    rw [hR x hx]
    exact mem_image_of_mem _ hx.1.1)
  refine ⟨v ∘ a ∘ w,hv.smooth.comp ha' ?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [comp_apply,hR x hx,hf x hx.1.1]
    exact mem_image_of_mem _ hx.2
  · intro x hx
    rw [comp_apply,comp_apply,hR x hx,hf x hx.1.1,ev _ hx.2]

theorem smooth_express (hf : ∀ x ∈ s, a (P.point x) = Q.point (f x))
    (h : A.Smooth B f s) : SmoothOn a (P.point '' s) := by
  apply SmoothOn.of_local
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨W,ow,ew⟩ := continuousOn_iff'.mp h.1 _ (B.chart (f x)).open_source
  have xw : x ∈ W := (ew.le ⟨B.center (f x),hx⟩).1
  obtain ⟨U,ou,eu⟩ := P.embedding.isInducing.isOpen_iff.mp
    ((A.chart x).open_source.inter ow)
  have ov (y : E) (hy : y ∈ s) (hyu : P.point y ∈ U) :
      y ∈ A.overlap B f s x (f x) := by
    obtain ⟨hs,hw⟩ := eu.le hyu
    exact ⟨⟨hy,hs⟩,(ew.ge ⟨hw,hy⟩).1⟩
  refine ⟨U,ou,eu.ge ⟨A.center x,xw⟩,?_⟩
  obtain ⟨g,hg,eg⟩ := h.2 x (f x)
  obtain ⟨u,hu,ue⟩ := P.coordinates x
  obtain ⟨v,hv,ve⟩ := Q.coordinates (f x)
  obtain ⟨w,hw,hl,_⟩ := hv.inverse_exists
  have hu' := hu.smooth.mono (show P.point '' s ∩ U ⊆ P.point '' (A.chart x).source by
    rintro _ ⟨⟨y,hy,rfl⟩,hyu⟩
    exact mem_image_of_mem _ (ov y hy hyu).1.2)
  have hg' := hg.comp hu' (by
    rintro _ ⟨⟨y,hy,rfl⟩,hyu⟩
    rw [ue y (ov y hy hyu).1.2]
    exact mem_image_of_mem _ (ov y hy hyu))
  have eq (y : E) (hy : y ∈ s) (hyu : P.point y ∈ U) :
      (g ∘ u) (P.point y) = v (Q.point (f y)) := by
    have h' := ov y hy hyu
    rw [comp_apply,ue y h'.1.2,eg y h',ve _ h'.2]
  refine (hw.smooth.comp hg' ?_).congr ?_
  · rintro _ ⟨⟨y,hy,rfl⟩,hyu⟩
    rw [eq y hy hyu]
    exact hv.maps (mem_image_of_mem _ (ov y hy hyu).2)
  · rintro _ ⟨⟨y,hy,rfl⟩,hyu⟩
    rw [comp_apply,eq y hy hyu,hl (mem_image_of_mem _ (ov y hy hyu).2),hf y hy]

theorem smooth_iff (h : ∀ x ∈ s, a (P.point x) = Q.point (f x)) :
    A.Smooth B f s ↔ SmoothOn a (P.point '' s) :=
  ⟨P.smooth_express Q h,P.smooth_of_express Q h⟩

end Realization
end Brunnian.Classifying
