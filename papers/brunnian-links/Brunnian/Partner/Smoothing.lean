module

public import Brunnian.Partner.Seam
public import Brunnian.Partner.Glue
public import Brunnian.Units.Paste
public import Brunnian.Basis.Collars

/-!
# Relative smooth gluing in the three orientations used in the proof

The same compactly supported boundary-germ theorem yields all three
rules. The interior piece is kept fixed in the first two, while the
exterior map is kept fixed for the last rule.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function Branched

namespace Partner

variable {X Y A C D : Region} {a f g : V → V}

theorem match_coordinates (ha : IsEmb a A (int4 X)) (hf : IsEmb f A (int4 Y)) :
    ∃ k, IsDiff k (a '' A) (f '' A) ∧ EqOn (k ∘ a) f A := by
  obtain ⟨l,hl,la,_⟩ := ha.onto_image.inverse_exists
  exact ⟨f ∘ l,hf.onto_image.comp hl,fun _ h => congrArg f (la h)⟩

theorem fix_first (b : SupportedBoundaryGerm)
    (mx : ManifoldDim 4 X) (my : ManifoldDim 4 Y) (ma : ManifoldDim 4 A)
    (ca : IsCompact A) (ha : IsEmb a A (int4 X)) (hf : IsEmb f A (int4 Y))
    (hg : IsEmb g ((X \ a '' int4 A) \ D) Y) (ag : ∀ z ∈ bd4 A, g (a z) = f z)
    (dis : Disjoint (g '' ((X \ a '' int4 A) \ D)) (f '' int4 A))
    (cc : IsCompact C) (dc : D ⊆ C) (ac : Disjoint (a '' A) C) :
    ∃ p, IsEmb p (X \ D) Y ∧ EqOn (p ∘ a) f A ∧ EqOn p g ((C \ D) ∩ X) ∧
      p '' ((X \ a '' int4 A) \ D) = g '' ((X \ a '' int4 A) \ D) := by
  obtain ⟨k,hk,ka⟩ := match_coordinates ha hf
  have gg : IsEmb g ((X \ a '' int4 A) \ D) (Y \ f '' int4 A) :=
    hg.restrict Subset.rfl fun _ h => ⟨hg.maps h,disjoint_left.mp dis (mem_image_of_mem g h)⟩
  have e : k '' (a '' bd4 A) = f '' bd4 A := by
    rw [← image_comp]
    exact image_congr (ka.mono edge_subset)
  have ek : EqOn k g (a '' bd4 A) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (ka hz.1).trans (ag z hz).symm
  obtain ⟨p,hp,pk,pg,im⟩ := Decomposition.attach b (Decomposition.of_emb mx ma ca ha)
    (Decomposition.of_emb my ma ca hf) cc ac dc hk.toIsEmb gg e ek
  exact ⟨p,hp,fun _ h => (pk (mem_image_of_mem a h)).trans (ka h),pg,im⟩

end Partner

theorem standard_paste (b : SupportedBoundaryGerm) : KnotUnits.RelativePaste := by
  intro X Y A D C a f g cx cy m c p cc dc dis
  have ha : IsEmb a A (int4 X.pts) := by
    rw [show int4 X.pts = X.pts from Body.int_eq_of_closed cx]
    exact p.source
  have hf : IsEmb f A (int4 Y.pts) := by
    rw [show int4 Y.pts = Y.pts from Body.int_eq_of_closed cy]
    exact p.first
  obtain ⟨d,hd,e,q,j⟩ := Partner.fix_first b X.manifold Y.manifold m c ha hf
    p.second p.agree p.disjoint cc dc dis.symm
  refine ⟨d,hd,e,q,?_⟩
  rw [← j,← image_congr e,image_comp,← image_union]
  apply congrArg (Set.image d)
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ a '' int4 A
    · exact Or.inl (image_mono inside_subset h)
    exact Or.inr ⟨⟨hx.1,h⟩,hx.2⟩
  · rintro (h | h)
    · exact ⟨p.source.maps.image_subset h,fun k => disjoint_right.mp dis h (dc k)⟩
    exact ⟨h.1.1,h.2⟩

theorem standard_gluing (b : SupportedBoundaryGerm) : SmoothGluing := by
  intro D X Y i cd cx hi j w hj hw dis e
  have c := closed_face X.manifold cx
  have ac : Disjoint (i.f '' D.pts) (bd4 X.pts) := disjoint_left.mpr
    fun _ h k => k.2 (hi.image_subset h)
  obtain ⟨p,hp,inner,outer,im⟩ := Partner.fix_first b X.manifold Y.manifold D.manifold
    cd (i.emb.restrict Subset.rfl hi) hj (D := ∅) (g := w)
    (by rw [sdiff_empty]; exact hw) e (by rw [sdiff_empty]; exact dis)
    c (empty_subset _) ac
  rw [sdiff_empty] at hp outer im
  exact ⟨p,hp,inner,fun _ h => outer ⟨h,h.1⟩,im⟩

theorem standard_attachment (b : SupportedBoundaryGerm) : Basis.CollarExtension := by
  intro H X Y mx my m c a j f ha hj hf ag K ck ki
  obtain ⟨k,hk,ka⟩ := Partner.match_coordinates ha hj
  have cc := ck.image_of_continuousOn (ha.smooth.continuousOn.mono (ki.trans inside_subset))
  have ac : Disjoint (X \ a '' int4 H) (a '' K) := disjoint_left.mpr
    fun _ h u => h.2 (image_mono ki u)
  have e : f '' (a '' bd4 H) = j '' bd4 H := by
    rw [← image_comp]
    exact image_congr ag
  have ek : EqOn f k (a '' bd4 H) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (ag z hz).trans (ka hz.1).symm
  obtain ⟨p,hp,pf,pk,im⟩ := Partner.Decomposition.attach b
    (Partner.Decomposition.of_emb mx m c ha).swap (Partner.Decomposition.of_emb my m c hj).swap
    cc ac (empty_subset _) hf (g := k) (by rw [sdiff_empty]; exact hk.toIsEmb) e ek
  rw [sdiff_empty] at hp pk im
  exact ⟨p,hp,pf,im.trans hk.image,fun z hz =>
    (pk ⟨mem_image_of_mem a hz,inside_subset (ha.maps (ki hz).1)⟩).trans (ka (ki hz).1)⟩

end Brunnian
