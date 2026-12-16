module

public import Brunnian.Background.Pass

/-!
# Finite simultaneous replacement

The induction retains every parametrized attaching equation and the
original outside boundary. It works for arbitrary compact pieces and
arbitrary boundary identifications, including the empty family.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

variable {ι : Type} {A T X Y : Four} {u v : ι → V → V} {r : V → V}
    {μ : ι → V → V} {s : Set ι} {i : ι}

theorem Tubes.insert_piece {H : Region} {f : V → V} (_hi : i ∉ s)
    (t : Tubes H Y.pts (fun j : s => v j.val))
    (e : IsEmb f H (int4 Y.pts)) (d : ∀ j : s, Disjoint (v j '' H) (f '' H))
    {w : ι → V → V} (wi : w i = f) (ws : ∀ j ∈ s, w j = v j) :
    Tubes H Y.pts (fun j : (insert i s : Set ι) => w j.val) := by
  have p (j : (insert i s : Set ι)) : j.val = i ∨ j.val ∈ s := j.property
  refine ⟨fun j => ?_,fun j k h => ?_⟩
  · rcases p j with a|a
    · rw [a,wi]
      exact e
    · rw [ws _ a]
      exact t.emb ⟨_,a⟩
  · change Disjoint (w j.val '' H) (w k.val '' H)
    have ne : j.val ≠ k.val := fun q => h (Subtype.ext q)
    rcases p j with a|a <;> rcases p k with b|b
    · exact (ne (a.trans b.symm)).elim
    · rw [a,wi,ws _ b]
      exact (d ⟨_,b⟩).symm
    · rw [ws _ a,b,wi]
      exact d ⟨_,a⟩
    · rw [ws _ a,ws _ b]
      exact t.disjoint (show (⟨_,a⟩ : s) ≠ ⟨_,b⟩ from fun q => ne (congrArg (fun i : s => i.val) q))

structure Filled (A T X Y : Four) (u v μ : ι → V → V) (s : Set ι) (r : V → V) : Prop where
  tubes : Tubes T.pts Y.pts (fun j : s => v j.val)
  outside : IsDiff r (drill A.pts X.pts (fun j : s => u j.val))
    (drill T.pts Y.pts (fun j : s => v j.val))
  attach : ∀ j ∈ s, ∀ z ∈ bd4 A.pts, r (u j z) = v j (μ j z)
  outer : r '' bd4 X.pts = bd4 Y.pts

theorem Filled.next (p : Filled A T X Y u v μ s r)
    (fill : SmoothReplacement) (ca : A.Compact) (ct : T.Compact)
    (t : Tubes A.pts X.pts u) (hs : s.Finite) (hi : i ∉ s)
    (hμ : IsDiff (μ i) (bd4 A.pts) (bd4 T.pts)) :
    ∃ Z : Four, ∃ w g, Filled A T X Z u w μ (insert i s) g := by
  classical
  let _ := hs.to_subtype
  have ein := t.missing_interior ca hs hi
  have e := (p.outside.on_inside 4).toIsEmb.comp ein
  change IsEmb (r ∘ u i) A.pts (int4 (drill T.pts Y.pts (fun j : s => v j.val))) at e
  rw [(p.tubes.exterior Y.manifold T.manifold ct).2.1] at e
  let a := Emb.ofMap A Y (Partner.emb_target e (sdiff_subset.trans inside_subset))
  have ha : MapsTo a.f A.pts (int4 Y.pts) := e.maps.mono_right sdiff_subset
  obtain ⟨Z,b,q,h⟩ := fill a ca ct ha (μ i) hμ
  have d (j : s) : Disjoint (v j '' T.pts) (a.f '' A.pts) :=
    disjoint_left.mpr fun _ hx hy => (e.maps.image_subset hy).2 (mem_iUnion.mpr ⟨j,hx⟩)
  obtain ⟨tq,dq,mq⟩ := h.pass ha ca ct p.tubes d
  let w (j : ι) := if j = i then b.f else q ∘ v j
  have wi : w i = b.f := by simp [w]
  have ws (j : ι) (hj : j ∈ s) : w j = q ∘ v j := by
    simp [w,show j ≠ i from fun e => hi (e ▸ hj)]
  have ew : (fun j : s => w j.val) = (fun j : s => q ∘ v j.val) :=
    funext fun j => ws _ j.property
  refine ⟨Z,w,q ∘ r,Tubes.insert_piece (v := fun j => q ∘ v j) hi tq
    (b.emb.restrict Subset.rfl h.interior) dq wi ws,?_,?_,?_⟩
  · rw [Tubes.drill_subfamily_insert,Tubes.drill_subfamily_insert,ew,wi]
    have o := p.outside.sdiff ((image_mono inside_subset).trans (t.omitted hi))
      (show r '' (u i '' int4 A.pts) = a.f '' int4 A.pts from (image_comp r (u i) _).symm)
    exact mq.comp o
  · intro j hj z hz
    rcases mem_insert_iff.mp hj with rfl|hj
    · rw [wi]
      exact h.onSeam z hz
    · rw [ws j hj,comp_apply,comp_apply,p.attach j hj z hz]
  · rw [image_comp,p.outer,h.outer]

theorem replace_subset (fill : SmoothReplacement) (ca : A.Compact) (ct : T.Compact)
    (t : Tubes A.pts X.pts u) (mark : ∀ i, IsDiff (μ i) (bd4 A.pts) (bd4 T.pts))
    (s : Set ι) (hs : s.Finite) :
    ∃ Y : Four, ∃ v r, Filled A T X Y u v μ s r := by
  induction s,hs using Set.Finite.induction_on with
  | empty =>
    refine ⟨X,fun _ => id,id,⟨fun j => j.property.elim,fun j => j.property.elim⟩,?_,
      fun _ h => h.elim,image_id _⟩
    simp only [drill,iUnion_of_empty,sdiff_empty]
    exact .id _
  | @insert i s hi hs ih =>
    obtain ⟨Y,v,r,p⟩ := ih
    exact p.next fill ca ct t hs hi (mark i)

theorem replace_all [Finite ι] (fill : SmoothReplacement) (ca : A.Compact) (ct : T.Compact)
    (t : Tubes A.pts X.pts u) (mark : ∀ i, IsDiff (μ i) (bd4 A.pts) (bd4 T.pts)) :
    ∃ Y : Four, ∃ v r, Tubes T.pts Y.pts v ∧
      IsDiff r (drill A.pts X.pts u) (drill T.pts Y.pts v) ∧
      (∀ i z, z ∈ bd4 A.pts → r (u i z) = v i (μ i z)) ∧
      r '' bd4 X.pts = bd4 Y.pts := by
  obtain ⟨Y,v,r,p⟩ := replace_subset fill ca ct t mark univ finite_univ
  have eq (H M : Region) (q : ι → V → V) :
      drill H M (fun j : (univ : Set ι) => q j.val) = drill H M q := by
    ext x
    simp [mem_drill]
  exact ⟨Y,v,r,p.tubes.reindex (a := fun i => (⟨i,mem_univ i⟩ : (univ : Set ι)))
    (fun _ _ h => congrArg Subtype.val h),by rw [← eq _ _ u,← eq _ _ v]; exact p.outside,
    fun i => p.attach i (mem_univ i),p.outer⟩

end Brunnian
