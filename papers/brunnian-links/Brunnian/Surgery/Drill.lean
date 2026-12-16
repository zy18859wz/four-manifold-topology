module

public import Brunnian.Links.Cores
public import Brunnian.Geometry.Reassembly
public import Brunnian.Surgery.Relations

/-!
# Finite drilling and meridians

Removing the first solid tube leaves an open neighborhood of all the
surviving tubes. Repeatedly use the single-piece van Kampen square.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

variable {ι : Type} {H : Region} {u : ι → V → V} {X A : Four}

theorem Tubes.after_cut (h : Tubes H X.pts u) (c : IsCompact H) (t : ι)
    (ha : A.pts = X.pts \ u t '' int4 H) :
    Tubes H A.pts (fun j : {j // j ≠ t} => u j.val) ∧
      drill H X.pts u = drill H A.pts (fun j : {j // j ≠ t} => u j.val) := by
  have he : A.pts ∩ (u t '' H)ᶜ = X.pts ∩ (u t '' H)ᶜ := by
    rw [ha]
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun ht => h.2 (image_mono inside_subset ht)⟩,h.2⟩⟩
  have ho := (c.image_of_continuousOn (h.emb t).smooth.continuousOn).isClosed.isOpen_compl
  refine ⟨⟨fun j => (h.emb j.val).restrict Subset.rfl ?_,
    fun _ _ hn => h.disjoint (Subtype.val_injective.ne hn)⟩,?_⟩
  · intro x hx
    exact Partner.inside_of_agree ((h.emb j.val).maps hx) ho
      (disjoint_left.mp (h.disjoint j.property) ⟨x,hx,rfl⟩) he
  · ext x
    rw [mem_drill,mem_drill,ha]
    refine ⟨fun hx => ⟨⟨hx.1,hx.2 t⟩,fun i => hx.2 i.val⟩,fun hx => ⟨hx.1.1,fun i => ?_⟩⟩
    by_cases hi : i = t
    · exact hi.symm ▸ hx.1.2
    · exact hx.2 ⟨i,hi⟩

theorem drill_empty [IsEmpty ι] (H X : Region) (u : ι → V → V) : drill H X u = X := by
  ext x
  simp [mem_drill]

theorem remove_one_card [Finite ι] (t : ι) :
    Nat.card {i // i ≠ t} < Nat.card ι := by
  classical
  let _ := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (x := t) (not_not.mpr rfl)

theorem drill_handles (P : ExcisionInputs) (std : HandleFacts) [Finite ι]
    (h : Tubes handle X.pts u) :
    ∃ (D : Four) (i : Emb D X), D.pts = drill handle X.pts u ∧ i.f = id ∧ Bijective i.π := by
  generalize hn : Nat.card ι = n
  induction n using Nat.strong_induction_on generalizing ι X with
  | ind n ih =>
    cases isEmpty_or_nonempty ι with
    | inl hempty =>
      exact ⟨X,Emb.id X,(drill_empty _ _ _).symm,rfl,bijective_id⟩
    | inr hne =>
      obtain ⟨t⟩ := hne
      obtain ⟨T,ht⟩ := std.model
      let a := Emb.ofMap T X (f := u t) (by rw [ht]; exact Partner.emb_region (h.emb t))
      have hi : MapsTo a.f T.pts (int4 X.pts) := by rw [ht]; exact (h.emb t).maps
      obtain ⟨B,b,hb,eb,ib,_⟩ := exterior_iso P a (by
        unfold Body.Compact; rw [ht]; exact std.compact) (std.seamIso ht) hi
      rw [ht] at hb
      obtain ⟨k,he⟩ := h.after_cut std.compact t hb
      obtain ⟨D,j,hD,ej,ij⟩ := ih _ ((remove_one_card t).trans_eq hn) k rfl
      exact ⟨D,b.comp j,hD.trans he.symm,show b.f ∘ j.f = _ by rw [eb,ej,id_comp],ib.comp ij⟩

theorem drill_handles_iso (P : ExcisionInputs) (std : HandleFacts) [Finite ι]
    (h : Tubes handle X.pts u) (i : Emb A X) (ha : A.pts = drill handle X.pts u)
    (hi : i.f = id) : Bijective i.π := by
  obtain ⟨D,j,hd,hj,bj⟩ := drill_handles P std h
  let e := Emb.incl A D (ha.trans hd.symm).le
  have be : Bijective e.π := e.bijective (by
    change IsDiff id A.pts D.pts
    rw [ha,hd]
    exact .id _)
  exact Partner.same_iso (j.comp e) i (by
    change EqOn (j.f ∘ id) _ _
    rw [hi,hj,id_comp]
    exact fun _ _ => rfl) (bj.comp be)

theorem Tubes.seam_emb [Finite ι] (h : Tubes handle X.pts u) (std : HandleFacts)
    (ha : A.pts = drill handle X.pts u) (t : ι) : IsEmb (u t) seam A.pts := by
  rw [ha]
  have i := h.face_in_drill std.compact t
  rw [std.boundary] at i
  exact (h.emb t).restrict seam_subset_handle (mapsTo_iff_image_subset.mpr i)

end Brunnian
