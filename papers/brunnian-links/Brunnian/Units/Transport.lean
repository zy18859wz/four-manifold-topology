module

public import Brunnian.Units.Oriented

/-! # Transport of punctured pairs, summing charts and the joined sphere -/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits
open Set Function Partner

variable {X Y Z W : Four} {K : Tubed X} {L : Tubed Y} {J : Tubed W}
  {g p : V → V}

theorem knot_image (h : J.tube = g ∘ L.tube) : g '' L.knot = J.knot := by
  rw [Tubed.knot,Tubed.knot,h,image_comp]

theorem FixedBall.map {s : ℝ} {b : V → V} (h : FixedBall s L b) (hb : IsEmb b (disk 4) Y.pts)
    (hg : IsDiff g Y.pts W.pts) (hj : J.tube = g ∘ L.tube) : FixedBall s J (g ∘ b) := by
  constructor
  · intro x hx
    rw [← h.cut x hx,← knot_image hj]
    constructor
    · rintro ⟨y,hy,e⟩
      exact hg.inj (L.knot_subset hy) (hb.maps hx) e ▸ hy
    · exact fun h => ⟨_,h,rfl⟩
  · obtain ⟨U,ho,hu,e⟩ := h.germ
    refine ⟨U,ho,hu,?_⟩
    intro x hx
    rw [comp_apply,e hx]
    unfold centerChart
    rw [hj]
    rfl

theorem moved_knot {b k : V → V} (hb : IsEmb b (disk 4) Y.pts)
    (hg : IsDiff g Y.pts W.pts) (hj : J.tube = g ∘ L.tube)
    (hl : LeftInvOn k g (Y.pts \ b '' int4 (disk 4))) :
    k '' (J.knot \ (g ∘ b) '' int4 (disk 4)) = L.knot \ b '' int4 (disk 4) := by
  have hin := hg.sdiff ((image_mono inside_subset).trans hb.maps.image_subset)
    (show g '' (b '' int4 (disk 4)) = (g ∘ b) '' int4 (disk 4) from (image_comp _ _ _).symm)
  have hs : L.knot \ b '' int4 (disk 4) ⊆ Y.pts \ b '' int4 (disk 4) :=
    sdiff_subset_sdiff_left L.knot_subset
  have he : g '' (L.knot \ b '' int4 (disk 4)) = J.knot \ (g ∘ b) '' int4 (disk 4) := by
    have e : L.knot \ b '' int4 (disk 4) = L.knot ∩ (Y.pts \ b '' int4 (disk 4)) :=
      Set.ext fun _ => ⟨fun h => ⟨h.1,L.knot_subset h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [e,hg.inj.image_inter L.knot_subset sdiff_subset,knot_image hj,hin.image]
    exact Set.ext fun _ => ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,J.knot_subset h.1,h.2⟩⟩
  rw [← he,← image_comp,image_congr (show EqOn (k ∘ g) id (L.knot \ b '' int4 (disk 4))
    from fun _ hx => hl (hs hx)),image_id]

theorem transport_sum_fixed (D : SumDiagram X.pts Y.pts Z.pts)
    (l : FixedBall 1 K D.leftBall) (r : FixedBall (-1) L D.rightBall)
    (hg : IsDiff g Y.pts W.pts) (hj : J.tube = g ∘ L.tube) (hp : IsDiff p Z.pts X.pts) :
    ∃ E : SumDiagram X.pts W.pts X.pts, FixedBall 1 K E.leftBall ∧
      FixedBall (-1) J E.rightBall ∧ joined K J E = p '' joined K L D := by
  let b := g ∘ D.rightBall
  have eb : IsEmb b (disk 4) (int4 W.pts) := (hg.on_inside 4).toIsEmb.comp D.second
  have h := hg.sdiff ((image_mono inside_subset).trans (emb_region D.second).maps.image_subset)
    (show g '' (D.rightBall '' int4 (disk 4)) = b '' int4 (disk 4) from (image_comp _ _ _).symm)
  obtain ⟨k,hk,hl,hr⟩ := h.inverse_exists
  let i := p ∘ D.left
  let j := p ∘ D.right ∘ k
  have ei := hp.toIsEmb.comp D.inl
  have ej := hp.toIsEmb.comp (D.inr.comp hk.toIsEmb)
  have cover : i '' (X.pts \ D.leftBall '' int4 (disk 4)) ∪ j '' (W.pts \ b '' int4 (disk 4)) =
      X.pts := by
    unfold i j
    rw [image_comp,image_comp,image_comp,hk.image,← image_union,D.cover,hp.image]
  have meet (x) (hx : x ∈ X.pts \ D.leftBall '' int4 (disk 4))
      (y) (hy : y ∈ W.pts \ b '' int4 (disk 4)) :
      i x = j y ↔ ∃ z ∈ sphere 3, D.leftBall z = x ∧ b z = y := by
    constructor
    · intro e
      have h₁ := hp.inj (D.inl.maps hx) (D.inr.maps (hk.maps hy)) e
      obtain ⟨z,hz,l',r'⟩ := (D.overlap _ hx _ (hk.maps hy)).mp h₁
      exact ⟨z,hz,l',(congrArg g r').trans (hr hy)⟩
    · rintro ⟨z,hz,h₁,h₂⟩
      have h₃ := hg.inj ((emb_region D.second).maps (show z ∈ disk 4 from ⟨hz.1,le_of_eq hz.2⟩))
        (hk.maps hy).1 (h₂.trans (hr hy).symm)
      exact congrArg p ((D.overlap _ hx _ (hk.maps hy)).mpr ⟨z,hz,h₁,h₃⟩)
  let E : SumDiagram X.pts W.pts X.pts := ⟨D.leftBall,b,i,j,D.first,eb,ei,ej,cover,meet⟩
  refine ⟨E,l,r.map (emb_region D.second) hg hj,?_⟩
  change (p ∘ D.left) '' (K.knot \ D.leftBall '' int4 (disk 4)) ∪
    (p ∘ D.right ∘ k) '' (J.knot \ (g ∘ D.rightBall) '' int4 (disk 4)) = _
  rw [image_comp,image_comp,image_comp,moved_knot (emb_region D.second) hg hj hl,
    ← image_union]
  rfl

theorem transport_sum (D : SumDiagram X.pts Y.pts Z.pts)
    (l : FixedBall 1 K D.leftBall) (r : FixedBall (-1) L D.rightBall)
    (hg : IsDiff g Y.pts W.pts) (hj : J.tube = g ∘ L.tube) (hp : IsDiff p Z.pts X.pts) :
    ∃ E : SumDiagram X.pts W.pts X.pts, OrientedSum K J E ∧ joined K J E = p '' joined K L D := by
  obtain ⟨E,a,b,h⟩ := transport_sum_fixed D l r hg hj hp
  exact ⟨E,⟨a.oriented,b.oriented⟩,h⟩

end Brunnian.KnotUnits
