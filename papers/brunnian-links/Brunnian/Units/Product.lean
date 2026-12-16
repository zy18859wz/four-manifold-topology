module

public import Brunnian.Units.Capping
public import Brunnian.Units.Factor
public import Brunnian.Partner.Partner

/-!
# Realizing and capping a marked product

The product of two arbitrary marked pieces can be realized by taking
a collar of the second and replacing a small handle in the collar by
the first piece. This does not require either boundary map on π₁ to be
an isomorphism. Capping the resulting outer face gives prescribed
coordinates on the seam of the new core.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits
open Set Function Partner

variable {A B P X : Four} {μ ν : V → V}

theorem replacement_back {H : Four} {a : Emb H B} {b : Emb A P} {σ f : V → V}
    (ha : MapsTo a.f H.pts (int4 B.pts)) (m : IsDiff μ (bd4 A.pts) (bd4 H.pts))
    (hl : LeftInvOn σ μ (bd4 A.pts)) (data : Replacement a b σ f) :
    ∃ g, Replacement b a μ g := by
  obtain ⟨g,hg,gl,_⟩ := data.outside.inverse_exists
  refine ⟨g,m,ha,hg,?_,?_⟩
  · intro x hx
    have e := data.onSeam (μ x) (m.maps hx)
    rw [hl hx] at e
    rw [← e]
    exact gl (image_bd_subset a ⟨_,m.maps hx,rfl⟩)
  · rw [← data.outer, ← image_comp,image_congr (show EqOn (g ∘ f) id (bd4 B.pts)
      from fun _ hy => gl (outside_bd_subset a ha hy)),image_id]

theorem product_exists (std : HandleFacts) (f : FillingTheorem) (collar : ProductCollarTheorem)
    (ann : AnnulusFacts rightHole leftHole rightAnnulus)
    (ca : A.Compact) (cb : B.Compact) (hm : Marking A μ) (hn : Marking B ν) :
    ∃ P : Four, P.Compact ∧ PairProduct A B μ ν P := by
  obtain ⟨H,hh⟩ := std.model
  have hc : H.Compact := by unfold Body.Compact; rw [hh]; exact std.compact
  obtain ⟨C,_⟩ := collar cb hn (1/2) (1/4) (by norm_num) (by norm_num)
    ∅ isCompact_empty (empty_subset _)
  have he : IsEmb (C.shell ∘ leftHole) H.pts B.pts := by
    rw [hh]
    exact C.emb.comp (emb_region ann.main)
  let a := Emb.ofMap H B he
  have hi : MapsTo a.f H.pts (int4 B.pts) := by
    rw [hh]
    exact C.slot_inside ann rfl
  have m : IsDiff μ (bd4 A.pts) (bd4 H.pts) := by rw [hh,std.boundary]; exact hm
  obtain ⟨σ,hs,hl,_⟩ := m.inverse_exists
  obtain ⟨P,b,g,cp,data⟩ := f a hc cb ca hi σ hs
  obtain ⟨_,d⟩ := replacement_back hi m hl data
  obtain ⟨t⟩ := recover_pair std ann rfl pairShell_right hh data.interior C hn rfl d
  exact ⟨P,cp,⟨t.normal⟩⟩

theorem disjoint_map {M N R : Region} {f : V → V} (hi : InjOn f R)
    (hm : M ⊆ R) (hn : N ⊆ R) (hd : Disjoint M N) : Disjoint (f '' M) (f '' N) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
  exact disjoint_left.mp hd hx (hi (hn hy) (hm hx) h ▸ hy)

def transport_product (G : PairDiagram A B μ ν P) {f : V → V} (hf : IsDiff f P.pts X.pts) :
    PairDiagram A B μ ν X where
  leftMark := G.leftMark
  rightMark := G.rightMark
  shell := f ∘ G.shell
  first := f ∘ G.first
  second := f ∘ G.second
  shellEmb := hf.toIsEmb.comp G.shellEmb
  firstEmb := (hf.on_inside 4).toIsEmb.comp G.firstEmb
  secondEmb := (hf.on_inside 4).toIsEmb.comp G.secondEmb
  outer := by rw [image_comp,G.outer]; exact hf.image_edge 4
  disjoint := by
    rw [image_comp,image_comp]
    exact disjoint_map hf.inj (emb_region G.firstEmb).maps.image_subset
      (emb_region G.secondEmb).maps.image_subset G.disjoint
  leftFree := by
    rw [image_comp,image_comp]
    exact disjoint_map hf.inj G.shellEmb.maps.image_subset
      ((image_mono inside_subset).trans (emb_region G.firstEmb).maps.image_subset) G.leftFree
  rightFree := by
    rw [image_comp,image_comp]
    exact disjoint_map hf.inj G.shellEmb.maps.image_subset
      ((image_mono inside_subset).trans (emb_region G.secondEmb).maps.image_subset) G.rightFree
  leftSeam := fun x hx => congrArg f (G.leftSeam x hx)
  rightSeam := fun x hx => congrArg f (G.rightSeam x hx)
  cover := by
    rw [image_comp,image_comp,image_comp,← image_union,← image_union,G.cover,hf.image]

theorem product_closed (r : RoundInputs) (std : HandleFacts) (f : FillingTheorem)
    (cp : P.Compact) (G : PairDiagram A B μ ν P) :
    ∃ (Z : Four) (K : Tubed Z) (D : PairDiagram A B μ ν K.ext),
      Z.Closed ∧ Diffeomorphic P.pts K.ext.pts ∧ EqOn D.shell K.tube seam := by
  have hs := G.shellEmb.on_image (outer_subset_shell std) G.outer
  obtain ⟨τ,m,hl,_⟩ := hs.inverse_exists
  obtain ⟨Z,K,hz,⟨C⟩⟩ := cap_marked r std f cp m
  refine ⟨Z,K,transport_product G C.diff,hz,⟨_,C.diff⟩,?_⟩
  intro x hx
  change C.j (G.shell x) = K.tube x
  rw [C.matchFace _ (hs.maps hx),hl hx]

end Brunnian.KnotUnits
