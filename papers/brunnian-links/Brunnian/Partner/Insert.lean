module

public import Brunnian.Partner.Glue
public import Brunnian.Partner.Patch

/-!
# Inserting a binary diagram in a round product ball

Extend the inverse boundary map over the standard handle. Then straighten
the resulting boundary germ. This gives literal agreement with the identity
near the boundary, so the insertion can be made by a smooth patch.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function

/-- Uniqueness of a collar germ relative to the boundary, by collar
uniqueness and isotopy extension (Hirsch, chapter 8 §1). -/
def CollarGermStraightening : Prop :=
  ∀ {X : Four}, X.Compact → ∀ K : Region, K ⊆ X.pts →
    (∃ U : Region, IsOpen U ∧ bd4 X.pts ⊆ U ∧ X.pts ∩ U ⊆ K) →
    ∀ f, IsEmb f K X.pts → EqOn f id (bd4 X.pts) →
      ∃ g, IsDiff g X.pts X.pts ∧ ∃ O : Region, IsOpen O ∧ bd4 X.pts ⊆ O ∧
        EqOn (g ∘ f) id (K ∩ O)

namespace Partner

variable {A B H : Four} {μ ν r s : V → V}

theorem handle_compact (std : HandleFacts) (model : H.pts = handle) : H.Compact := by
  unfold Body.Compact; rw [model]; exact std.compact

theorem complement_compact (std : HandleFacts) (io : OpenInteriors)
    (hr : IsEmb r handle (int4 handle)) :
    IsCompact (handle \ r '' int4 handle) := by
  obtain ⟨H, model⟩ := std.model
  have h : IsEmb r H.pts H.pts := by rw [model]; exact emb_region hr
  rw [← model]
  exact outside_compact io (Emb.ofMap H H h) (handle_compact std model)

theorem pair_compact (std : HandleFacts) (io : OpenInteriors) : IsCompact pairShell := by
  have he : pairShell = leftAnnulus ∩ rightAnnulus := by
    ext x
    simp only [pairShell, leftAnnulus, rightAnnulus, mem_sdiff, mem_inter_iff, mem_union]
    tauto
  rw [he]
  exact (complement_compact std io (leftHole_emb std)).inter
    (complement_compact std io (rightHole_emb std))

theorem pair_near_boundary (std : HandleFacts) :
    ∃ U : Region, IsOpen U ∧ seam ⊆ U ∧ handle ∩ U ⊆ pairShell := by
  have hl := std.compact.image_of_continuousOn (leftHole_emb std).smooth.continuousOn
  have hr := std.compact.image_of_continuousOn (rightHole_emb std).smooth.continuousOn
  refine ⟨_, (hl.union hr).isClosed.isOpen_compl, ?_, ?_⟩
  · intro x hx
    rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact (std.boundary.ge hx).2 ((leftHole_emb std).maps hy)
    · exact (std.boundary.ge hx).2 ((rightHole_emb std).maps hy)
  · intro x hx
    exact ⟨hx.1, fun hz => hx.2 (union_subset_union (image_mono inside_subset)
      (image_mono inside_subset) hz)⟩

theorem straighten_pair (std : HandleFacts) (lp : HandleExtension) (cg : CollarGermStraightening)
    (model : H.pts = handle) (d : PairDiagram B A ν μ H) :
    ∃ p, IsDiff p H.pts handle ∧ ∃ O : Region, IsOpen O ∧ seam ⊆ O ∧
      EqOn (p ∘ d.shell) id (pairShell ∩ O) := by
  have hs : IsDiff d.shell seam seam :=
    d.shellEmb.on_image (seam_pair std) (by rw [d.outer, model, std.boundary])
  obtain ⟨q, hq, hl, _⟩ := hs.inverse_exists
  obtain ⟨g, hg, he⟩ := lp q hq
  have hg' : IsDiff g H.pts H.pts := by rw [model]; exact hg
  have hb : bd4 H.pts = seam := by rw [model]; exact std.boundary
  have hi : EqOn (g ∘ d.shell) id (bd4 H.pts) := by
    rw [hb]
    exact fun _ hx => (he (hs.maps hx)).trans (hl hx)
  have sub : pairShell ⊆ H.pts := by rw [model]; exact sdiff_subset
  have near : ∃ U : Region, IsOpen U ∧ bd4 H.pts ⊆ U ∧ H.pts ∩ U ⊆ pairShell := by
    rw [hb, model]; exact pair_near_boundary std
  obtain ⟨k, hk, O, ho, hsub, heq⟩ := cg (handle_compact std model) pairShell sub near _
    (hg'.toIsEmb.comp d.shellEmb) hi
  rw [hb] at hsub
  exact ⟨k ∘ g, by exact (show H.pts = handle from model) ▸ hk.comp hg', O, ho, hsub, heq⟩

/-- Identifying the handle in the shell changes no point outside the
chosen product ball. -/
theorem insert_shell (std : HandleFacts) (io : OpenInteriors)
    (hr : IsEmb r handle (int4 handle)) (hs : IsEmb s pairShell handle)
    {O : Region} (ho : IsOpen O) (hsub : seam ⊆ O) (heq : EqOn s id (pairShell ∩ O)) :
    ∃ F, IsEmb F ((handle \ r '' int4 handle) ∪ r '' pairShell) handle ∧
      EqOn F id (handle \ r '' int4 handle) ∧ EqOn (F ∘ r) (r ∘ s) pairShell := by
  let D := handle \ r '' int4 handle
  let E := r '' pairShell
  have hd : IsClosed D := (complement_compact std io hr).isClosed
  have he : IsCompact E := (pair_compact std io).image_of_continuousOn
    (hr.smooth.continuousOn.mono sdiff_subset)
  obtain ⟨v, hv, vl, _⟩ := (hr.onto_image.restrict_image
    (show pairShell ⊆ handle from sdiff_subset)).inverse_exists
  let f := r ∘ s ∘ v
  have hf : IsEmb f E (int4 handle) := hr.comp (hs.comp hv.toIsEmb)
  have hi : EqOn (f ∘ r) (r ∘ s) pairShell := fun _ hx => congrArg (r ∘ s) (vl hx)
  have near : ∀ x ∈ D ∩ E, ∃ U : Region, IsOpen U ∧ x ∈ U ∧ EqOn f id (E ∩ U) := by
    rintro _ ⟨hD, ⟨x, hx, rfl⟩⟩
    have hb : x ∈ seam := std.boundary.le ⟨hx.1, fun h => hD.2 ⟨x, h, rfl⟩⟩
    obtain ⟨U, hu, hrx, hm⟩ := preimage_open_at hv.smooth.continuousOn
      (mem_image_of_mem r hx) ho (by rw [vl hx]; exact hsub hb)
    refine ⟨U, hu, hrx, ?_⟩
    rintro _ ⟨⟨z, hz, rfl⟩, hzu⟩
    have hzO := hm (show r z ∈ E ∩ U from ⟨mem_image_of_mem r hz, hzu⟩)
    rw [vl hz] at hzO
    exact (hi hz).trans (congrArg r (heq ⟨hz, hzO⟩))
  have back : ∀ x ∈ E, f x ∈ D → x ∈ D := by
    rintro _ ⟨x, hx, rfl⟩ hfx
    have hfx' : (r ∘ s) x ∈ D := by rw [← hi hx]; exact hfx
    change r (s x) ∈ D at hfx'
    have hb : s x ∈ seam := std.boundary.le ⟨hs.maps hx,
      fun h => hfx'.2 ⟨s x, h, rfl⟩⟩
    have eq : s x = x := hs.inj (seam_pair std hb) hx (heq ⟨seam_pair std hb, hsub hb⟩)
    rwa [eq] at hfx'
  obtain ⟨F, hF, hout, hin⟩ := patch_identity hd he hf near back
  refine ⟨F, emb_target hF.toIsEmb (union_subset sdiff_subset
    (emb_region hf).maps.image_subset), hout, ?_⟩
  exact fun _ hx => (hin (mem_image_of_mem r hx)).trans (hi hx)

end Partner
end Brunnian

