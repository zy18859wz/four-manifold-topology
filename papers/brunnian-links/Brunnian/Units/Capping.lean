module

public import Brunnian.Units.Paste
public import Brunnian.Partner.Change

/-!
# Closing a marked exterior and recognizing the capped pair

Attach a cap by replacing the standard handle in the round sphere.
Conversely, a handle exterior gives a diffeomorphism to the standard
pair by extending the actual mismatch in boundary coordinates over the
handle, then straightening collars on the handle side.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits
open Set Function

variable {A X : Four} {μ : V → V}

/-- An identification of a compact marked piece with the exterior of
the attached core. Boundary values use the specified normal coordinates. -/
structure Capping (A : Four) (μ : V → V) {X : Four} (K : Tubed X) where
  j : V → V
  diff : IsDiff j A.pts K.ext.pts
  matchFace : ∀ x ∈ bd4 A.pts, j x = K.tube (μ x)

def Tubed.capping (K : Tubed X) : Capping K.ext K.mark K :=
  ⟨id, .id _, fun _ hx => (K.tube_mark hx).symm⟩

theorem cut_face {A X : Region} {b : V → V} (hb : IsEmb b A X) :
    (X \ b '' int4 A) ∩ b '' A = b '' bd4 A := by
  ext x
  constructor
  · rintro ⟨⟨_,hn⟩,a,ha,rfl⟩
    exact ⟨a, ⟨ha, fun h => hn ⟨a,h,rfl⟩⟩,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    refine ⟨⟨hb.maps ha.1, ?_⟩,a,ha.1,rfl⟩
    rintro ⟨c,hc,eq⟩
    exact ha.2 (hb.inj (inside_subset hc) ha.1 eq ▸ hc)

theorem cut_cover {A X : Region} {b : V → V} (hb : IsEmb b A X) :
    (X \ b '' int4 A) ∪ b '' A = X := by
  refine Subset.antisymm (union_subset sdiff_subset hb.maps.image_subset) (fun x hx => ?_)
  by_cases h : x ∈ b '' int4 A
  · exact Or.inr (image_mono inside_subset h)
  · exact Or.inl ⟨hx,h⟩

theorem cap_marked (r : RoundInputs) (std : HandleFacts) (f : FillingTheorem)
    (ca : A.Compact) (hm : Marking A μ) :
    ∃ (X : Four) (K : Tubed X), X.Closed ∧ Nonempty (Capping A μ K) := by
  obtain ⟨H,hh⟩ := std.model
  obtain ⟨S,hs,cs⟩ := r.sphereModel
  have hc : H.Compact := by unfold Body.Compact; rw [hh]; exact std.compact
  have eh : IsEmb Round.h H.pts S.pts := by rw [hh,hs]; exact Round.h_emb
  let a := Emb.ofMap H S eh
  have hi : MapsTo a.f H.pts (int4 S.pts) := by rw [show int4 S.pts = S.pts from Body.int_eq_of_closed cs]; exact a.emb.maps
  obtain ⟨ν,hν,hl,_⟩ := (show IsDiff μ (bd4 A.pts) seam from hm).inverse_exists
  have hd : IsDiff ν (bd4 H.pts) (bd4 A.pts) := by rw [hh,std.boundary]; exact hν
  obtain ⟨Y,b,g,cy,w⟩ := f a hc cs.1 ca hi ν hd
  have c : Y.Closed := ⟨cy, by
    change bd4 Y.pts = ∅
    rw [← w.outer, show bd4 S.pts = ∅ from cs.2, image_empty]⟩
  let t := g ∘ Round.k
  have ht : IsDiff t cap (Y.pts \ b.f '' int4 A.pts) := by
    apply w.outside.comp
    change IsDiff Round.k cap (S.pts \ Round.h '' int4 H.pts)
    rw [hs,hh]
    exact Round.cap_cut std
  have et := Partner.emb_target ht.toIsEmb sdiff_subset
  have hmatch (x) (hx : x ∈ bd4 A.pts) : b.f x = t (μ x) := by
    have hs' := hm.maps hx
    have hv := w.onSeam (μ x) (by rw [hh,std.boundary]; exact hs')
    rw [hl hx] at hv
    change b.f x = g (Round.k (μ x))
    rw [← Round.seam_agree hs']
    exact hv.symm
  have face : b.f '' bd4 A.pts = t '' seam := by
    rw [image_congr (show EqOn b.f (t ∘ μ) (bd4 A.pts) from hmatch), image_comp, hm.image]
  obtain ⟨E,he⟩ := Partner.model_image b.emb.onto_image
  have bi : IsDiff b.f A.pts E.pts := b.emb.on_image Subset.rfl he.symm
  have ce : E.Compact := by
    unfold Body.Compact
    rw [he]
    exact ca.image_of_continuousOn b.emb.smooth.continuousOn
  have be : bd4 E.pts = t '' seam := (bi.image_edge 4).symm.trans face
  have ext : E.pts = Y.pts \ t '' int4 cap := by
    rw [he]
    apply Round.outside_region et
    · rw [ht.image,cut_cover b.emb]
    · rw [ht.image,cut_face b.emb,face,r.capFace]
  let K : Tubed Y := ⟨t,et,E,ext,ce,be⟩
  exact ⟨Y,K,c,⟨b.f,bi,hmatch⟩⟩

theorem Tubed.standard_pair (K : Tubed X) (r : RoundInputs) (std : HandleFacts)
    (p : RelativePaste) (lp : HandleExtension) (c : X.Closed)
    (d : Diffeomorphic K.ext.pts handle) :
    ∃ f, IsDiff f X.pts (sphere 4) ∧ EqOn (f ∘ K.tube) Round.k cap ∧ f '' K.knot = belt := by
  obtain ⟨S,hs,cs⟩ := r.sphereModel
  obtain ⟨e,he⟩ := d
  have hδ : IsDiff (e ∘ K.tube) seam seam := by
    have hb : IsDiff e (bd4 K.ext.pts) (bd4 handle) := he.on_edge 4
    rw [std.boundary] at hb
    exact hb.comp K.tube_face
  obtain ⟨δ,hd,hl,_⟩ := hδ.inverse_exists
  obtain ⟨g,hg,matchSeam⟩ := lp δ hd
  have eg : IsDiff (Round.h ∘ g ∘ e) (X.pts \ K.tube '' int4 cap)
      (S.pts \ Round.k '' int4 cap) := by
    rw [← K.extPts, hs]
    exact (Round.handle_cut r.capFace).comp (hg.comp he)
  have ek : IsEmb Round.k cap S.pts := by rw [hs]; exact Round.k_emb
  have agree (x) (hx : x ∈ bd4 cap) :
      (Round.h ∘ g ∘ e) (K.tube x) = Round.k x := by
    have hx' := r.capFace.le hx
    have h := (matchSeam (hδ.maps hx')).trans (hl hx')
    exact (congrArg Round.h h).trans (Round.seam_agree hx')
  obtain ⟨f,hf,fix⟩ := p.full c cs r.capModel r.capCompact K.emb ek eg agree
  rw [hs] at hf
  exact ⟨f,hf,fix,by rw [knot, ← image_comp, image_congr (fix.mono belt_subset_cap),
    Round.k_belt]⟩

end Brunnian.KnotUnits
