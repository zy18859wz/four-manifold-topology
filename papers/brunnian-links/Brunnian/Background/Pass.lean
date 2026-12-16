module

public import Brunnian.Background.Filling

/-!
# Disjoint pieces transported through a replacement

The comparison on outsides identifies the complements of the *closed*
pieces in the two interiors. This ensures that a later replacement also
takes place strictly inside the new manifold.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

variable {A X T Y : Four} {ι : Type} {u : ι → V → V} {i : ι}

theorem one_interior {f : V → V} (h : IsEmb f A.pts (int4 X.pts)) (c : A.Compact) :
    inside 4 (X.pts \ f '' int4 A.pts) = int4 X.pts \ f '' A.pts := by
  have t : Tubes A.pts X.pts (fun _ : Unit => f) :=
    ⟨fun _ => h,fun _ _ ne => (ne rfl).elim⟩
  simpa only [drill_single,iUnion_const] using (t.exterior X.manifold A.manifold c).2.1

theorem Tubes.missing_interior (t : Tubes A.pts X.pts u) (c : A.Compact)
    {S : Set ι} (hs : S.Finite) (hi : i ∉ S) :
    IsEmb (u i) A.pts (int4 (drill A.pts X.pts (fun j : S => u j.val))) := by
  let _ := hs.to_subtype
  rw [(t.subfamily S).exterior X.manifold A.manifold c |>.2.1]
  refine (t.emb i).restrict Subset.rfl fun x hx => ⟨(t.emb i).maps hx,?_⟩
  intro h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  exact disjoint_left.mp (t.disjoint (show i ≠ j.val from fun e => hi (e.symm ▸ j.property)))
    ⟨x,hx,rfl⟩ hj

namespace Replacement

variable {a : Emb A X} {b : Emb T Y} {μ r : V → V}
    {H : Region} {v : ι → V → V}

theorem pass (h : Replacement a b μ r) (ha : MapsTo a.f A.pts (int4 X.pts))
    (ca : A.Compact) (ct : T.Compact) (t : Tubes H X.pts v)
    (dis : ∀ i, Disjoint (v i '' H) (a.f '' A.pts)) :
    Tubes H Y.pts (fun i => r ∘ v i) ∧
      (∀ i, Disjoint ((r ∘ v i) '' H) (b.f '' T.pts)) ∧
      IsDiff r (drill H X.pts v \ a.f '' int4 A.pts)
        (drill H Y.pts (fun i => r ∘ v i) \ b.f '' int4 T.pts) := by
  have e := h.outside.on_inside 4
  rw [one_interior (a.emb.restrict Subset.rfl ha) ca,
    one_interior (b.emb.restrict Subset.rfl h.interior) ct] at e
  have emb (i : ι) : IsEmb (v i) H (int4 X.pts \ a.f '' A.pts) := by
    exact (t.emb i).restrict Subset.rfl (fun x hx =>
      ⟨(t.emb i).maps hx,disjoint_left.mp (dis i) ⟨x,hx,rfl⟩⟩)
  have sub (i : ι) : v i '' H ⊆ X.pts \ a.f '' int4 A.pts :=
    fun _ hx => ⟨(t.maps i).image_subset hx,fun he =>
      disjoint_left.mp (dis i) hx (image_mono inside_subset he)⟩
  refine ⟨⟨fun i => Partner.emb_target (e.toIsEmb.comp (emb i)) sdiff_subset,?_⟩,?_,?_⟩
  · intro i j ne
    rw [image_comp,image_comp]
    exact (t.disjoint ne).image h.outside.inj (sub i) (sub j)
  · intro i
    exact disjoint_left.mpr fun _ hx => ((e.toIsEmb.comp (emb i)).maps.image_subset hx).2
  · unfold drill
    rw [sdiff_right_comm X.pts,sdiff_right_comm Y.pts]
    apply h.outside.sdiff (iUnion_subset fun i => (image_mono inside_subset).trans (sub i))
    rw [image_iUnion]
    exact iUnion_congr fun i => (image_comp r (v i) _).symm

end Replacement
end Brunnian
