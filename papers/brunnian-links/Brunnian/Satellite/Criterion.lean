module

public import Brunnian.Satellite.Group
public import Brunnian.Links.Deletion
public import Brunnian.Links.Avoidance

/-!
# The deletion criterion

This file is independent of Freedman–Quinn and of the existence of any
exotic knot. The trivial-word direction does not even require cyclicity.
The nontrivial-word direction is relative to the two conditions on the
specified companion.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

variable {ι : Type} {M : Four} {K : Tubed M} {w : FreeGroup ι}
    {U D : LinkData ι}

structure Excluded (D : LinkData ι) : Prop where
  exterior : ¬ FitsJ D.X
  complement : ¬ FitsJ D.O
  surgery : ¬ FitsJ D.Y

/-- Independent of all markings and orientations. -/
structure Different (D U : LinkData ι) : Prop where
  exterior : ¬ Diffeomorphic D.X.pts U.X.pts
  complement : ¬ Diffeomorphic D.O.pts U.O.pts
  surgery : ¬ Diffeomorphic D.Y.pts U.Y.pts
  pair : ¬ PairDiff (sphere 4) D.L U.L

namespace Excluded

variable [Finite ι]

theorem different (h : Excluded D) (R : RecognitionInputs) (un : Spanned U.L (sphere 4)) :
    Different D U := by
  obtain ⟨x,o,y⟩ := U.standard_fits R un
  exact ⟨fun e => h.exterior (x.congr e),fun e => h.complement (o.congr e),
    fun e => h.surgery (y.congr e),fun e => h.complement (o.congr (D.pair_complement U e))⟩

theorem not_spanned (h : Excluded D) (R : RecognitionInputs) : ¬ Spanned D.L (sphere 4) :=
  fun un => h.exterior (D.standard_fits R un).1

theorem no_sphere_summand (h : Excluded D) (R : RecognitionInputs) (hb : D.HasBasis)
    {N : Four} (hn : HomotopyFourSphere N) (s : ℕ) : ¬ WithHandles s N.pts D.Y.pts :=
  fun t => h.not_spanned R
    (D.recognition_summand R.basis R.std R.shapes hb hn.1 (hn.trivial R.link) t).2

end Excluded

theorem excluded_of_inclusion [Finite ι] {A : Four} (P : LinkInputs) (face : bd4 cap = seam)
    (op : SurgeryInputs) (std : HandleFacts) (no : NoEssentialJ A)
    {x : D.X.π} (h : IncludedGenerator A D.X x) (ne : x ≠ 1) : Excluded D := by
  obtain ⟨a,e,_,he⟩ := h
  have es : a.Essential := ⟨e zGen,he ▸ ne⟩
  obtain ⟨j,_,bj⟩ := D.in_open P face
  obtain ⟨k,bk,_⟩ := D.in_surgery op std
  exact ⟨no.obstructs a es,no.obstructs (j.comp a) (j.essential_comp a bj.1 es),
    no.obstructs (k.comp a) (k.essential_comp a bk.1 es)⟩

namespace Satellite
variable [Finite ι] (S : Satellite K w U D)
include S

theorem spanned_of_trivial (P : AvoidanceInputs) (hw : w = 1) : Spanned D.L (sphere 4) := by
  obtain ⟨j,hj,_⟩ := U.in_open P.link P.shapes.capFace
  have h : Represents U.O S.t 1 := by
    have a := S.axis.map j
    have he : S.b w = 1 := (congrArg S.b hw).trans (map_one S.b)
    rwa [hj,id_comp,he,map_one] at a
  have hu : IsEmb S.t handle (int4 U.O.pts) := by
    have i := P.dimension.interior j
    rw [hj] at i
    exact S.tube.restrict Subset.rfl (fun _ hz => i (S.tube.maps hz))
  have ht : Tubes handle U.O.pts (fun _ : Unit => S.t) :=
    ⟨fun _ => hu,fun _ _ ne => False.elim (ne (Subsingleton.elim _ _))⟩
  have a := U.span_away P S.unlink ht (fun _ => h)
  rw [drill_single] at a
  exact a.map S.to_sphere S.component

theorem unlink_of_trivial (P : AvoidanceInputs) (hw : w = 1) :
    Isotopic true (sphere 4) ∅ D.L U.L :=
  (S.spanned_of_trivial P hw).isotopic S.unlink P.shapes.move P.shapes.diskFace

theorem exclude (P : AxisInputs) (E : EssentialInputs)
    (hk : Hypothesis11 K) (hw : w ≠ 1) : Excluded D := by
  obtain ⟨b,_,hi⟩ := S.companion_group P E.basis.surgery E.lift.cut hk.2.1
  exact excluded_of_inclusion P.link P.shapes.capFace E.basis.surgery P.std (hk.obstruction E)
    hi (fun e => hw (b.injective (e.trans (map_one b).symm)))

theorem deleted (P : RecognitionInputs) {A : Set ι} {V W : LinkData A}
    (hv : ∀ j : A, V.u j = U.u j.val) (hd : ∀ j : A, W.u j = D.u j.val) :
    ∃ T : Satellite K (retain A w) V W, T.t = S.t ∧ T.f = S.f := by
  obtain ⟨b,hb,ha⟩ := U.deletion_axis P.basis P.std P.shapes S.b S.basis hv S.axis
  have hi : int4 U.X.pts ⊆ int4 V.X.pts := by
    rw [U.interior_eq P.shapes.capFace,V.interior_eq P.shapes.capFace]
    apply sdiff_subset_sdiff_right
    exact iUnion_subset (fun j => by rw [hv]; exact subset_iUnion (fun i => U.u i '' cap) j.val)
  have he : V.L = fun j : A => U.L j.val := by
    funext j
    rw [LinkData.L,hv]
    rfl
  refine ⟨⟨S.round,he.symm ▸ S.unlink.subfamily A,b,hb,S.t,
    Partner.emb_target S.tube hi,ha,S.f,S.identify,?_⟩,rfl,rfl⟩
  intro j
  rw [hd,hv,S.coordinates]

theorem proper_unlink (P : RecognitionInputs) (Q : AvoidanceInputs)
    {A : Set ι} (hw : retain A w = 1) :
    Isotopic true (sphere 4) ∅ (fun i : A => D.L i.val) (fun i : A => U.L i.val) := by
  obtain ⟨V,hv⟩ := U.sublink P.link A
  obtain ⟨W,hd⟩ := D.sublink P.link A
  obtain ⟨T,_⟩ := S.deleted P (V := V) (W := W) (congrFun hv) (congrFun hd)
  have h := T.unlink_of_trivial Q hw
  have ew : W.L = fun i : A => D.L i.val := by
    funext i
    rw [LinkData.L,hd]
    rfl
  have ev : V.L = fun i : A => U.L i.val := by
    funext i
    rw [LinkData.L,hv]
    rfl
  rwa [ew,ev] at h

end Satellite

/-- Proposition 3.3, for any choice of tubular data induced on the sublinks.
The statement also permits the empty family. -/
theorem proposition_3_3 [Finite ι] (S : Satellite K w U D) (P : RecognitionInputs)
    (Q : AvoidanceInputs) (G : AxisInputs) (E : EssentialInputs)
    {A : Set ι} {V W : LinkData A} (hv : ∀ j : A, V.u j = U.u j.val)
    (hd : ∀ j : A, W.u j = D.u j.val) :
    (retain A w = 1 → Isotopic true (sphere 4) ∅ W.L V.L) ∧
    (retain A w ≠ 1 → Hypothesis11 K → Excluded W) := by
  obtain ⟨T,_⟩ := S.deleted P hv hd
  exact ⟨T.unlink_of_trivial Q,fun hw hk => T.exclude G E hk hw⟩

variable {I : Four} [Finite ι]

theorem Excluded.interior (h : Excluded D) (P : LinkInputs)
    (hi : I.pts = int4 D.X.pts) : ¬ FitsJ I :=
  fun fit => h.complement (fit.congr (by rw [hi]; exact (D.collar P).1.symm))

/-- The deletion test for the pointed interior as specified in Proposition 3.3. -/
theorem proposition_3_3_interior (S : Satellite K w U D) (P : RecognitionInputs)
    (Q : AvoidanceInputs) (G : AxisInputs) (E : EssentialInputs)
    {A : Set ι} {V W : LinkData A} (hv : ∀ j : A, V.u j = U.u j.val)
    (hd : ∀ j : A, W.u j = D.u j.val) (hi : I.pts = int4 W.X.pts) :
    (retain A w = 1 → Isotopic true (sphere 4) ∅ W.L V.L) ∧
    (retain A w ≠ 1 → Hypothesis11 K → ¬ FitsJ W.X ∧ ¬ FitsJ I ∧ ¬ FitsJ W.Y) := by
  obtain ⟨pos,neg⟩ := proposition_3_3 S P Q G E hv hd
  refine ⟨pos,fun hw hk => ?_⟩
  have x := neg hw hk
  exact ⟨x.exterior,x.interior P.link hi,x.surgery⟩

end Brunnian
