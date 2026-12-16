module

public import Brunnian.Background.Many
public import Brunnian.Background.Products
public import Brunnian.Partner.LinkCut

/-! # Both directions of framed surgery from one smooth replacement theorem -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Packing

variable {H T B : Region} {X : Four} {ι : Type} [Finite ι] {u : ι → V → V}

theorem replace_common (f : SmoothReplacement) (mh : ∃ A : Four, A.pts = H)
    (mt : ∃ D : Four, D.pts = T) (ch : IsCompact H) (ct : IsCompact T)
    (h : bd4 H = B) (k : bd4 T = B) (t : Tubes H X.pts u) :
    ∃ (Y : Four) (v : ι → V → V) (p : V → V), Tubes T Y.pts v ∧
      IsDiff p (drill H X.pts u) (drill T Y.pts v) ∧
      (∀ i z, z ∈ B → p (u i z) = v i z) ∧ (X.Closed → Y.Closed) := by
  obtain ⟨A,rfl⟩ := mh
  obtain ⟨D,rfl⟩ := mt
  have e : IsDiff id (bd4 A.pts) (bd4 D.pts) := by rw [h,k]; exact .id _
  obtain ⟨Y,v,p,t',hp,attach,outer⟩ :=
    replace_all (A := A) (T := D) (μ := fun _ => id) f ch ct t (fun _ => e)
  refine ⟨Y,v,p,t',hp,fun i z hz => attach i z (h.ge hz),fun cx => ⟨?_,?_⟩⟩
  · have c := (t.compact_exterior X.manifold cx.1).image_of_continuousOn hp.smooth.continuousOn
    rw [hp.image] at c
    rw [Body.Compact,← t'.cover ct]
    exact (t'.compact ct).union c
  · rw [show edge 4 Y.pts = _ from outer.symm,show bd4 X.pts = ∅ from cx.2,image_empty]

theorem standard_surgery_existence (f : SmoothReplacement) : SurgeryExistence := by
  intro κ _ M v t
  obtain ⟨Y,w,p,a,b,c,_⟩ := replace_common f model_handle model_cap standard_shapes.handleCpt
    standard_shapes.capCpt standard_shapes.handleFace standard_shapes.capFace t
  exact ⟨Y,w,p,t,a,b,c⟩

theorem standard_link_fill (f : SmoothReplacement) (cx : X.Closed) (t : Tubes cap X.pts u) :
    ∃ (Y : Four) (v : ι → V → V) (p : V → V), Y.Closed ∧ CircleSurgery Y.pts X.pts v u p := by
  obtain ⟨Y,v,p,t',hp,eq,c⟩ := replace_common f model_cap model_handle standard_shapes.capCpt
    standard_shapes.handleCpt standard_shapes.capFace standard_shapes.handleFace t
  obtain ⟨g,hg,hl,_⟩ := hp.inverse_exists
  refine ⟨Y,v,g,c cx,t',t,hg,fun i z hz => ?_⟩
  rw [← eq i z hz]
  exact hl (t.face_in_drill standard_shapes.capCpt i
    ⟨z,standard_shapes.capFace.ge hz,rfl⟩)

end Brunnian
