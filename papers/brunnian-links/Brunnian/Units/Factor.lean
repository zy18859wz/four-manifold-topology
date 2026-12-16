module

public import Brunnian.Units.Collar
public import Brunnian.Units.Marking

/-!
# A factor of a marked product diffeomorphic to H

The outside face and either inner seam carry the same fundamental group
of the twice-punctured product. Thus either seam maps isomorphically to
the group of the total manifold whenever the latter is a handle. Van
Kampen then implies that the whole filling maps isomorphically.
Injectivity on the seam follows directly from the composite map.
-/

@[expose] public section

noncomputable section

namespace Brunnian.KnotUnits

open Function Set Partner

theorem outer_subset_shell (std : HandleFacts) : seam ⊆ pairShell := by
  rw [pairShell_left]
  intro x hx
  refine ⟨Turn.outer_subset std hx, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact (std.boundary.ge hx).2 ((rightHole_emb std).maps (inside_subset hy))

theorem left_subset_shell (std : HandleFacts) : leftHole '' seam ⊆ pairShell := by
  rw [pairShell_left]
  intro x hx
  exact ⟨Turn.inner_subset std hx,
    fun h => disjoint_left.mp holes_disjoint (image_mono seam_subset_handle hx)
      (image_mono inside_subset h)⟩

/-- The two inclusions are tracked separately, including the affine
coordinates used on the chosen inner seam. -/
theorem shell_face_isos (std : HandleFacts) (exc : ExcisionInputs)
    {f g : V → V} {R : Region} (ann : AnnulusFacts f g R)
    (ef : IsEmb f handle (int4 handle)) (sub : f '' seam ⊆ pairShell)
    (ps : pairShell = R \ g '' int4 handle)
    {D : Body 3} (hD : D.pts = seam) :
    ∃ (S : Four) (l o : Emb D S), S.pts = pairShell ∧ l.f = f ∧ o.f = id ∧
      Bijective l.π ∧ Bijective o.π := by
  obtain ⟨H, hH⟩ := std.model
  obtain ⟨W, hW⟩ := ann.model
  have he : IsEmb g H.pts (int4 W.pts) := by rw [hH, hW]; exact ann.main
  let a := Emb.ofMap H W (emb_region he)
  have hc : H.Compact := by rw [Body.Compact, hH]; exact std.compact
  obtain ⟨S, i, hS, hi, bi, _⟩ := exterior_iso exc a hc (std.seamIso hH) he.maps
  have hs : S.pts = pairShell := by
    change S.pts = W.pts \ g '' int4 H.pts at hS
    rw [hS, hW, hH, ps]
  have hl : IsEmb f D.pts S.pts := by
    rw [hD, hs]
    exact ef.restrict seam_subset_handle
      (mapsTo_iff_image_subset.mpr sub)
  have ho : D.pts ⊆ S.pts := by rw [hD, hs]; exact outer_subset_shell std
  let l := Emb.ofMap D S hl
  let o := Emb.incl D S ho
  refine ⟨S, l, o, hs, rfl, rfl, iso_before i l bi ?_, iso_before i o bi ?_⟩
  · apply ann.inner hD hW
    change i.f ∘ f = f
    rw [hi, id_comp]
  · apply ann.outer hD hW
    change i.f ∘ id = id
    rw [hi, id_comp]

variable {A B P : Four} {μ ν : V → V} {C : Body 3}

theorem factor_boundary_iso (std : HandleFacts) (exc : ExcisionInputs)
    {f g : V → V} {R : Region} (ann : AnnulusFacts f g R)
    (ef : IsEmb f handle (int4 handle)) (sub : f '' seam ⊆ pairShell)
    (ps : pairShell = R \ g '' int4 handle)
    (G : PairDiagram A B μ ν P) (hd : Diffeomorphic P.pts handle)
    {H : Four} {η : V → V} (mark : Marking H η)
    (a : Emb H P) (ha : ∀ x ∈ bd4 H.pts, a.f x = G.shell (f (η x)))
    (i : Emb C H) (hC : C.pts = bd4 H.pts)
    (hi : i.f = id) : Bijective (a.comp i).π := by
  obtain ⟨H, hH⟩ := std.model
  obtain ⟨D, _, hD', _⟩ := std.seamIso hH
  have hD : D.pts = seam := by rw [hD', hH, std.boundary]
  obtain ⟨S, l, o, hS, hl, ho, bl, bo⟩ := shell_face_isos std exc ann ef sub ps hD
  have hs : IsEmb G.shell S.pts P.pts := by rw [hS]; exact G.shellEmb
  let s := Emb.ofMap S P hs
  have hout : IsDiff (s.comp o).f D.pts (bd4 P.pts) := by
    apply (s.comp o).emb.on_image Subset.rfl
    change (G.shell ∘ o.f) '' D.pts = _
    rw [ho, comp_id, hD, G.outer]
  obtain ⟨k, hk, bk⟩ := Emb.of_diffeomorphic P H (by rw [hH]; exact hd)
  have bkso := iso_through_boundary (std.seamIso hH) (k.comp (s.comp o))
    ((hk.on_edge 4).comp hout)
  have bs := iso_after s o bo (iso_before k (s.comp o) bk bkso)
  have hu : IsDiff η C.pts D.pts := by rw [hC, hD]; exact mark
  let u := Emb.ofMap C D hu.toIsEmb
  apply same_iso ((s.comp l).comp u) _ _
    (iso_comp _ _ (iso_comp s l bs bl) (u.bijective hu))
  intro x hx
  change G.shell (l.f (η x)) = a.f (i.f x)
  rw [hl, hi, id_eq, ha x (hC.le hx)]

/-- A boundary mapping isomorphically onto the ambient group
is a π₁-isomorphism, as is the inclusion of the entire compact piece. -/
theorem factors_of_boundary_iso (exc : ExcisionInputs) (a : Emb A P)
    (ha : MapsTo a.f A.pts (int4 P.pts)) (hc : A.Compact)
    (i : Emb C A) (hC : C.pts = bd4 A.pts) (hi : i.f = id)
    (h : Bijective (a.comp i).π) :
    Bijective a.π ∧ Bijective i.π := by
  have bi : Injective i.π := fun _ _ eq => h.1 (congrArg a.π eq)
  obtain ⟨W, hW, _⟩ := exc.cut a hc ha (hC ▸ C.isConnected)
  obtain ⟨l, b, _, _, p⟩ := exc.vanKampen a hc ha hW i hC hi
  have bl : Injective l.π := by
    intro x y he
    exact h.1 ((p.comm x).trans ((congrArg b.π he).trans (p.comm y).symm))
  have ba : Bijective a.π := by
    refine ⟨p.left_injective bi bl, ?_⟩
    intro z
    obtain ⟨x, hx⟩ := h.2 z
    exact ⟨i.π x, hx⟩
  exact ⟨ba, iso_before a i ba h⟩

theorem intoHandle_of_factor (pr : ProductInputs) (a : Emb A P)
    (ha : MapsTo a.f A.pts (int4 P.pts)) (ba : Bijective a.π)
    (hd : Diffeomorphic P.pts handle) : IntoHandle A := by
  obtain ⟨I, j, _, hI, hj, bj, _⟩ := pr.collar P
  have hm : MapsTo a.f A.pts I.pts := by rw [hI]; exact ha
  let b := Emb.ofMap A I (a.emb.restrict Subset.rfl hm)
  refine ⟨I, b, ?_, iso_before j b bj (same_iso a (j.comp b) ?_ ba)⟩
  · rw [hI]
    exact hd.inside 4
  · intro x _
    exact (congrFun hj (a.f x)).symm

/-- The group-theoretic part of the forward implication of Theorem 2.4. -/
theorem first_factor (std : HandleFacts) (exc : ExcisionInputs) (pr : ProductInputs)
    (ann : AnnulusFacts leftHole rightHole leftAnnulus)
    (G : PairDiagram A B μ ν P) (hd : Diffeomorphic P.pts handle) (hc : A.Compact)
    (i : Emb C A) (hC : C.pts = bd4 A.pts) (hi : i.f = id) :
    BoundaryIso A ∧ IntoHandle A := by
  let a := Emb.ofMap A P (emb_region G.firstEmb)
  have h := factor_boundary_iso std exc ann (leftHole_emb std) (left_subset_shell std)
    pairShell_left G hd G.leftMark a G.leftSeam i hC hi
  obtain ⟨ba, b⟩ := factors_of_boundary_iso exc a G.firstEmb.maps hc i hC hi h
  have hdC : Diffeomorphic C.pts seam := by rw [hC]; exact ⟨μ, G.leftMark⟩
  exact ⟨⟨C, i, hC, hdC, hi, b⟩, intoHandle_of_factor pr a G.firstEmb.maps ba hd⟩

/-- Same conclusion on the other side, with no change of markings
or appeal to commutativity of the operation. -/
theorem second_factor (std : HandleFacts) (exc : ExcisionInputs) (pr : ProductInputs)
    (ann : AnnulusFacts rightHole leftHole rightAnnulus)
    (G : PairDiagram A B μ ν P) (hd : Diffeomorphic P.pts handle) (hc : B.Compact)
    (i : Emb C B) (hC : C.pts = bd4 B.pts) (hi : i.f = id) :
    BoundaryIso B ∧ IntoHandle B := by
  let a := Emb.ofMap B P (emb_region G.secondEmb)
  have h := factor_boundary_iso std exc ann (rightHole_emb std) (right_seam_subset std)
    pairShell_right G hd G.rightMark a G.rightSeam i hC hi
  obtain ⟨ba, b⟩ := factors_of_boundary_iso exc a G.secondEmb.maps hc i hC hi h
  have hdC : Diffeomorphic C.pts seam := by rw [hC]; exact ⟨ν, G.rightMark⟩
  exact ⟨⟨C, i, hC, hdC, hi, b⟩, intoHandle_of_factor pr a G.secondEmb.maps ba hd⟩

end Brunnian.KnotUnits
