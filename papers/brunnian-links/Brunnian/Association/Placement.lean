module

public import Brunnian.Association.Triple
public import Brunnian.Partner.Smoothing

/-!
# Embedding the punctured regrouped sum

Identify Z minus the open ball with its two pieces. The twice-punctured
Q already embeds in X. Relative smooth collar gluing extends the map
over the punctured P without changing it at any point of Q.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Association.Triple
open Set Function KnotUnits

variable {P Q N Y X Z : Four} (T : Triple P Q N Y X Z)

def ball := T.middle.right ∘ T.inner.leftBall
def domain := punctured Z.pts T.ball

theorem ball_emb (cz : Z.Closed) : IsEmb T.ball (disk 4) (int4 Z.pts) := by
  rw [Basis.closed_int cz]
  exact T.middle.inr.comp (T.inner.first.restrict Subset.rfl T.inner_maps)

theorem first_emb (cz : Z.Closed) : IsEmb T.middle.left T.first (int4 T.domain) := by
  have k : IsEmb T.middle.left T.first Z.pts := by
    rw [first,← T.same]
    exact T.middle.inl
  rw [domain,puncture_inside cz (T.ball_emb cz)]
  refine k.restrict Subset.rfl fun x hx => ⟨k.maps hx,?_⟩
  rintro ⟨z,hz,h⟩
  have hx' : x ∈ punctured P.pts T.middle.leftBall := by rw [T.same]; exact hx
  obtain ⟨w,hw,_,e⟩ := (T.middle.overlap _ hx' _ (T.inner_maps hz)).mp h.symm
  exact disjoint_left.mp T.disjoint ⟨z,hz,rfl⟩ ⟨w,Basis.sphere_disk 3 hw,e⟩

theorem place (cp : P.Closed) :
    IsDiff T.middle.right T.center (T.domain \ T.middle.left '' int4 T.first) := by
  have s := FixedGluing.outside standard_round_inputs cp T.middle
  have e : T.middle.right '' (T.inner.leftBall '' int4 (disk 4)) =
      T.ball '' int4 (disk 4) := (image_comp _ _ _).symm
  have u := s.sdiff ((image_mono inside_subset).trans T.inner_maps.image_subset) e
  rw [sdiff_right_comm Z.pts,T.same] at u
  exact u

theorem extend (a : Basis.CollarExtension) (cp : P.Closed) (cx : X.Closed) (cz : Z.Closed) :
    ∃ l, IsEmb l T.domain X.pts ∧
      EqOn (l ∘ T.middle.right) (T.outer.right ∘ T.inner.left) T.center ∧
      l '' (T.middle.left '' T.first) = T.outer.left '' T.first := by
  obtain ⟨k,hk,lk,_⟩ := (T.place cp).inverse_exists
  have pf := FixedGluing.puncture_facts standard_round_inputs cp T.outer.first
  have zf := FixedGluing.puncture_facts standard_round_inputs cz (T.ball_emb cz)
  have h : IsEmb T.outer.left T.first (int4 X.pts) := by
    rw [Basis.closed_int cx]
    exact T.outer.inl
  have t := FixedGluing.outside standard_round_inputs cp T.outer
  have g := t.toIsEmb.comp ((T.inner.inl.restrict T.center_sub T.center_maps).comp hk.toIsEmb)
  have e (x : V) (hx : x ∈ bd4 T.first) :
      (T.outer.right ∘ T.inner.left ∘ k) (T.middle.left x) = T.outer.left x := by
    obtain ⟨w,hw,rfl⟩ := pf.2.2.le hx
    have f := FixedGluing.seam standard_round_inputs T.middle hw
    rw [T.same] at f
    rw [f,comp_apply,comp_apply,lk (T.middle_face hw)]
    exact (congrArg T.outer.right (T.parameters (Basis.sphere_disk 3 hw))).trans
      (FixedGluing.seam standard_round_inputs T.outer hw).symm
  obtain ⟨l,hl,eq,im,_⟩ := a zf.1 X.manifold pf.1 pf.2.1 (T.first_emb cz) h g e
    isCompact_empty (empty_subset _)
  refine ⟨l,hl,?_,im⟩
  intro y hy
  rw [comp_apply,eq ((T.place cp).maps hy),comp_apply,comp_apply,lk hy]
  rfl

theorem covered (cp : P.Closed) {l : V → V}
    (e : EqOn (l ∘ T.middle.right) (T.outer.right ∘ T.inner.left) T.center)
    (im : l '' (T.middle.left '' T.first) = T.outer.left '' T.first)
    (cz : Z.Closed) :
    l '' T.domain ∪ (T.outer.right ∘ T.inner.right) '' T.last = X.pts := by
  rw [Basis.image_decomp (T.first_emb cz) l,im,← (T.place cp).image,← image_comp,
    image_congr e,union_comm _ (T.outer.left '' T.first)]
  exact T.cover

end Brunnian.Association.Triple
