module

public import Brunnian.Partner.Product
public import Brunnian.Geometry.Excision

/-!
# Calculus of unbased fundamental group isomorphisms

These lemmas compare the actual maps, without requiring chosen whiskers
to compose strictly. The change of base path is an inner automorphism.
-/

@[expose] public section
noncomputable section

namespace Brunnian.Partner

open Set Function CategoryTheory ContinuousMap

variable {a b c : ℕ} {X : Body a} {Y : Body b} {Z : Body c}

theorem same_iso (i j : Emb X Y) (h : EqOn i.f j.f X.pts) (hi : Bijective i.π) :
    Bijective j.π := by
  obtain ⟨u, hu⟩ := (i.induced.congr h).conjugate j.induced
  have eq : (j.π : X.π → Y.π) = (MulAut.conj u) ∘ i.π := funext hu
  rw [eq]
  exact (MulAut.conj u).bijective.comp hi

theorem iso_comp (j : Emb Y Z) (i : Emb X Y) (hj : Bijective j.π) (hi : Bijective i.π) :
    Bijective (j.comp i).π := hj.comp hi

theorem iso_before (j : Emb Y Z) (i : Emb X Y) (hj : Bijective j.π)
    (h : Bijective (j.comp i).π) : Bijective i.π :=
  (Bijective.of_comp_iff' hj i.π).mp h

theorem iso_after (j : Emb Y Z) (i : Emb X Y) (hi : Bijective i.π)
    (h : Bijective (j.comp i).π) : Bijective j.π :=
  (Bijective.of_comp_iff j.π hi).mp h

/-- A homotopy equivalence induces an isomorphism with any basing. -/
theorem iso_of_equivalence (i : Emb X Y) (E : X.pts ≃ₕ Y.pts)
    (he : ∀ x : X.pts, (E x).val = i.f x.val) : Bijective i.π := by
  let P := FundamentalGroupoidFunctor.equivOfHomotopyEquiv E
  let e : P.functor.obj X.obj ≅ Y.obj :=
    (Groupoid.isoEquivHom _ _).symm ⟦PathConnectedSpace.somePath (E X.base) Y.base⟧
  let r : X.π ≃* FundamentalGroup Y.pts (E X.base) :=
    P.fullyFaithfulFunctor.mulEquivEnd X.obj
  let t : FundamentalGroup Y.pts (E X.base) ≃* Y.π := e.conj
  have h : Induces X Y i.f (r.trans t).toMonoidHom :=
    ⟨E.toFun, he, e, fun _ => rfl⟩
  exact same_iso ⟨i.f, _, i.emb, h⟩ i (fun _ _ => rfl) (r.trans t).bijective

theorem iso_of_homotopic_id (i : Emb X X)
    (h : i.emb.map.Homotopic (ContinuousMap.id X.pts)) : Bijective i.π := by
  let E : X.pts ≃ₕ X.pts := ⟨i.emb.map, ContinuousMap.id _, h, h⟩
  exact iso_of_equivalence i E (fun _ => rfl)

theorem iso_through_boundary {A : Four} (bd : BoundaryIso A) (f : Emb X A)
    (hf : IsDiff f.f X.pts (bd4 A.pts)) : Bijective f.π := by
  obtain ⟨D, i, hD, _, hi, bi⟩ := bd
  have d : IsDiff f.f X.pts D.pts := hD.symm ▸ hf
  let j := Emb.ofMap X D d.toIsEmb
  exact same_iso (i.comp j) f (fun x _ => congrFun hi (f.f x))
    (iso_comp i j bi (j.bijective d))

theorem emb_target {f : V → V} {A B C : Region} (h : IsEmb f A B) (hBC : B ⊆ C) :
    IsEmb f A C := h.restrict Subset.rfl (fun _ hx => hBC (h.maps hx))

theorem emb_region {f : V → V} {A B : Region} (h : IsEmb f A (int4 B)) :
    IsEmb f A B := emb_target h inside_subset

theorem image_bd_subset {A X : Four} (i : Emb A X) :
    i.f '' bd4 A.pts ⊆ X.pts \ i.f '' int4 A.pts := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨i.emb.maps hx.1, ?_⟩
  rintro ⟨y, hy, he⟩
  exact hx.2 (i.emb.inj (inside_subset hy) hx.1 he ▸ hy)

theorem outside_bd_subset {A X : Four} (i : Emb A X)
    (hi : MapsTo i.f A.pts (int4 X.pts)) :
    bd4 X.pts ⊆ X.pts \ i.f '' int4 A.pts := by
  intro x hx
  exact ⟨hx.1, fun ⟨_, hy, he⟩ => hx.2 (he ▸ hi (inside_subset hy))⟩

end Brunnian.Partner

