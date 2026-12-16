module

public import Brunnian.Partner.Affine

/-! # The two complementary product annuli -/

@[expose] public section
noncomputable section

namespace Brunnian
open Set Function

namespace Partner

variable {f g : V → V} {R : Region}

/-- Van Kampen gives an isomorphism for the inclusion, also when the
pointed model for the outside has already been chosen. -/
theorem outside_iso (exc : ExcisionInputs) {A W X : Four} (j : Emb A X) (hc : A.Compact)
    (hb : BoundaryIso A) (hi : MapsTo j.f A.pts (int4 X.pts))
    (hw : W.pts = X.pts \ j.f '' int4 A.pts) :
    ∃ i : Emb W X, i.f = id ∧ Bijective i.π := by
  obtain ⟨_, k, hD, _, hk, bk⟩ := hb
  obtain ⟨_, i, _, hi', bi, _⟩ := exterior_generator exc j hc hi hw k hD hk bk
  exact ⟨i, hi', bi⟩

theorem seam_incl_iso (std : HandleFacts) {H : Four} (model : H.pts = handle)
    {D : Body 3} (hD : D.pts = seam) (i : Emb D H) (hi : i.f = id) :
    Bijective i.π := by
  apply iso_through_boundary (std.seamIso model)
  rw [hi, hD, model, std.boundary]
  exact IsDiff.id _

theorem annulus_facts (std : HandleFacts) (io : OpenInteriors) (exc : ExcisionInputs)
    (he : R = handle \ f '' int4 handle)
    (hf : IsEmb f handle (int4 handle)) (hg : IsEmb g handle (int4 handle))
    (hd : Disjoint (f '' handle) (g '' handle))
    (bf : ∀ {H : Four}, H.pts = handle → ∀ i : Emb H H, i.f = f → Bijective i.π)
    (bg : ∀ {H : Four}, H.pts = handle → ∀ i : Emb H H, i.f = g → Bijective i.π) :
    AnnulusFacts f g R := by
  have cut {X : Four} (model : X.pts = handle) : IsEmb f X.pts (int4 X.pts) := by
    rw [model]; exact hf
  have cp {X : Four} (model : X.pts = handle) : X.Compact := by
    unfold Body.Compact; rw [model]; exact std.compact
  have inc {X W : Four} (model : X.pts = handle) (hW : W.pts = R) :
      ∃ p : Emb W X, p.f = id ∧ Bijective p.π := by
    let j := Emb.ofMap X X (emb_region (cut model))
    apply outside_iso exc j (cp model) (std.seamIso model) (cut model).maps
    change W.pts = X.pts \ f '' int4 X.pts
    rw [hW, he, model]
  obtain ⟨H, hH⟩ := std.model
  let a := Emb.ofMap H H (emb_region (cut hH))
  have hi : MapsTo a.f H.pts (int4 H.pts) := (cut hH).maps
  obtain ⟨W, _, hw, _, _, hint⟩ := exterior_iso exc a (cp hH) (std.seamIso hH) hi
  have eq : W.pts = R := by
    rw [hw, he]
    change H.pts \ f '' int4 H.pts = _
    rw [hH]
  have edgeEq : bd4 R = seam ∪ f '' seam := by
    rw [← eq, outside_boundary a hi (cp hH) hw hint]
    change bd4 H.pts ∪ f '' bd4 H.pts = _
    rw [hH, std.boundary]
  refine ⟨⟨W, eq⟩, ?_, edgeEq, ?_, ?_, ?_, ?_⟩
  · have cc : IsCompact (H.pts \ f '' int4 H.pts) := outside_compact io a (cp hH)
    rwa [he, ← hH]
  · apply hg.restrict Subset.rfl
    intro x hx
    have notin : g x ∉ f '' handle := fun h => disjoint_left.mp hd h ⟨x, hx, rfl⟩
    have hin : g x ∈ R := by
      rw [he]
      exact ⟨inside_subset (hg.maps hx), fun h => notin (image_mono inside_subset h)⟩
    by_contra h
    have hb := edgeEq.subset (show g x ∈ bd4 R from ⟨hin, h⟩)
    rcases hb with h' | h'
    · exact (std.boundary.ge h').2 (hg.maps hx)
    · exact notin (image_mono (std.boundary.ge.trans edge_subset) h')
  · intro H' W' hH' hW' i hi'
    obtain ⟨p, hp, bp⟩ := inc hH' hW'
    apply iso_before p i bp
    apply bg hH'
    change p.f ∘ i.f = g
    rw [hp, hi', id_comp]
  · intro D W' hD hW' i hi'
    obtain ⟨p, hp, bp⟩ := inc hH hW'
    apply iso_before p i bp
    apply seam_incl_iso std hH hD
    change p.f ∘ i.f = id
    rw [hp, hi', id_comp]
  · intro D W' hD hW' i hi'
    obtain ⟨p, hp, bp⟩ := inc hH hW'
    have sub : D.pts ⊆ H.pts := by rw [hD, hH, ← std.boundary]; exact edge_subset
    let d := Emb.incl D H sub
    have bd := seam_incl_iso std hH hD d rfl
    apply iso_before p i bp
    apply same_iso (a.comp d) _ _ (iso_comp a d (bf hH a rfl) bd)
    intro x _
    change f x = p.f (i.f x)
    rw [hp, hi', id_eq]

end Partner

theorem leftHole_iso {H : Four} (model : H.pts = handle) (i : Emb H H) (hi : i.f = leftHole) :
    Bijective i.π :=
  fiberBall_iso model i hi (by norm_num) (by norm_num)

theorem rightHole_iso {H : Four} (model : H.pts = handle) (i : Emb H H) (hi : i.f = rightHole) :
    Bijective i.π :=
  fiberBall_iso model i hi (by norm_num) (by norm_num)

theorem leftAnnulusFacts (std : HandleFacts) (io : OpenInteriors) (exc : ExcisionInputs) :
    AnnulusFacts leftHole rightHole leftAnnulus :=
  Partner.annulus_facts std io exc rfl (leftHole_emb std) (rightHole_emb std) holes_disjoint
    leftHole_iso rightHole_iso

theorem rightAnnulusFacts (std : HandleFacts) (io : OpenInteriors) (exc : ExcisionInputs) :
    AnnulusFacts rightHole leftHole rightAnnulus :=
  Partner.annulus_facts std io exc rfl (rightHole_emb std) (leftHole_emb std) holes_disjoint.symm
    rightHole_iso leftHole_iso

theorem pairShell_right : pairShell = rightAnnulus \ leftHole '' int4 handle := by
  ext x
  simp only [pairShell, rightAnnulus, mem_sdiff, mem_union]
  tauto

theorem pairShell_left : pairShell = leftAnnulus \ rightHole '' int4 handle := by
  ext x
  simp only [pairShell, leftAnnulus, mem_sdiff, mem_union]
  tauto

end Brunnian

