module

public import Brunnian.TheoremA
public import Brunnian.Branched.Complete
public import Brunnian.Units.Unknot

/-!
# The branch component

An embedded spanning disk gives the compact exterior of a standard
component, with the original tubular neighborhood retained. For a
satellite, triviality after deleting the other components supplies the
disk. No group or smooth hypothesis on the companion is needed here.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

variable {ι κ : Type} {L : ι → Region} {X : Region}

theorem Spanned.bounds (h : Spanned L X) (i : ι) : Bounds (L i) X := by
  obtain ⟨b,hb,_,he⟩ := h
  exact ⟨b i,hb i,he i⟩

theorem Spanned.reindex (h : Spanned L X) {e : κ → ι} (he : Injective e) :
    Spanned (L ∘ e) X := by
  obtain ⟨b,hb,hd,hL⟩ := h
  exact ⟨b ∘ e,fun _ => hb _,fun _ _ h => hd (he.ne h),fun _ => hL _⟩

theorem Bounds.handle (P : RecognitionInputs) {u : V → V}
    (h : Bounds (u '' belt) (sphere 4)) (hu : IsEmb u cap (int4 (sphere 4))) :
    Diffeomorphic (sphere 4 \ u '' int4 cap) Brunnian.handle := by
  obtain ⟨R⟩ := P.basis.gluing.round
  have hs : Bounds (R.c '' belt) (sphere 4) := by rw [← R.pts]; exact R.spans
  obtain ⟨H,e⟩ := (bounds_iff_spanned.mp h).isotopic (bounds_iff_spanned.mp hs)
    P.shapes.move P.shapes.diskFace
  have hd := H.diff (empty_subset _)
  have t : Tubes cap R.S.pts (fun _ : Unit => H.last ∘ u) := by
    rw [R.pts]
    exact (show Tubes cap (sphere 4) (fun _ : Unit => u) from
      ⟨fun _ => hu,fun _ _ hn => (hn (Subsingleton.elim _ _)).elim⟩).post hd
  have t' : Tubes cap R.S.pts (fun _ : Unit => R.c) :=
    ⟨fun _ => R.emb,fun _ _ hn => (hn (Subsingleton.elim _ _)).elim⟩
  obtain ⟨g,hg,_,he⟩ := P.uniq t t' (fun j => by rw [image_comp]; exact e j)
  have a := (hg.toIsEmb.on_image (t.maps ()).image_subset (he ())).image_inside 4
  rw [← (t.emb ()).onto_image.image_inside 4,← R.emb.onto_image.image_inside 4] at a
  change g '' ((H.last ∘ u) '' int4 cap) = R.c '' int4 cap at a
  rw [image_comp] at a
  rw [R.pts] at hg
  have hf := (hg.comp hd).sdiff
    ((image_mono (show int4 cap ⊆ cap from inside_subset)).trans
      (Partner.emb_region hu).maps.image_subset)
    (show (g ∘ H.last) '' (u '' int4 cap) = R.c '' int4 cap by rw [image_comp,a])
  refine Diffeomorphic.trans ⟨_,hf⟩ (Diffeomorphic.symm ⟨R.other,?_⟩)
  rw [← R.pts]
  exact R.exterior

theorem Spanned.handle (P : RecognitionInputs) {D : LinkData ι}
    (h : Spanned D.L (sphere 4)) (i : ι) :
    Diffeomorphic (sphere 4 \ D.u i '' int4 cap) Brunnian.handle :=
  Bounds.handle P (h.bounds i) (D.tubes.emb i)

theorem Satellite.branch_disk [Finite ι] {M : Four} {K : Tubed M}
    {w : FreeGroup ι} {U D : LinkData ι} (S : Satellite K w U D)
    (P : RecognitionInputs) (Q : AvoidanceInputs) (hm : 2 ≤ Nat.card ι)
    (hw : BrunnianWord w) (i : ι) : Bounds (D.L i) (sphere 4) := by
  have ne : ({i} : Set ι) ≠ univ := by
    intro h
    have e : Nat.card ι = 1 := (show Nat.card ↥(univ : Set ι) = Nat.card ι from Nat.card_univ).symm.trans
      ((congrArg (fun s : Set ι => Nat.card s) h).symm.trans Nat.card_unique)
    omega
  have a := S.proper_unlink P Q (hw.deleted ne)
  obtain ⟨H,he⟩ := a
  have hi : D.L i ⊆ sphere 4 := (D.system P.basis.belt_model).sub i
  apply Bounds.of_map (H.diff (empty_subset _)) hi
  rw [show H.last '' D.L i = U.L i from he ⟨i,rfl⟩]
  exact S.unlink.bounds i

theorem Satellite.branch_handle [Finite ι] {M : Four} {K : Tubed M}
    {w : FreeGroup ι} {U D : LinkData ι} (S : Satellite K w U D)
    (P : RecognitionInputs) (Q : AvoidanceInputs) (hm : 2 ≤ Nat.card ι)
    (hw : BrunnianWord w) (i : ι) :
    Diffeomorphic (sphere 4 \ D.u i '' int4 cap) Brunnian.handle :=
  Bounds.handle P (S.branch_disk P Q hm hw i) (D.tubes.emb i)

end Brunnian
