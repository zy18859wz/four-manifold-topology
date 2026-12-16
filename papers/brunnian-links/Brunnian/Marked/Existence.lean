module

public import Brunnian.Marked.Slot

/-!
# Realization of a finite family by successive ordinary gluings

Initially all the entries are copies of the uncut handle. A single
replacement changes one slot and transports all the other coordinates
by the exterior diffeomorphism. Induction works for any finite set of
labels, including the empty set.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Marked

open Set Function Partner

variable {ι : Type} {A B : ι → Entry} {u : ι → V → V} {X Y : Four}
    {i : ι} {r g : V → V}

namespace Diagram

theorem Slot.build {d : Diagram A u X} (s : Slot d i (B i) Y r g)
    (eq : ∀ j, j ≠ i → B j = A j) : Nonempty (Diagram B u Y) := by
  classical
  let p (j : ι) := if j = i then g else r ∘ d.put j
  have pi : p i = g := ite_eq_left rfl
  have pj {j : ι} (a : j ≠ i) : p j = r ∘ d.put j := ite_eq_right a
  have pe (j : ι) : IsEmb (p j) (B j).piece.pts (int4 Y.pts) := by
    by_cases a : j = i
    · subst j; rw [pi]; exact s.new
    rw [pj a,eq j a]
    exact s.move a
  have se : IsEmb (r ∘ d.shell) (shellSet u) Y.pts :=
    emb_target (s.exterior.toIsEmb.comp
      (d.shellEmb.restrict Subset.rfl (d.shell_outside i))) sdiff_subset
  refine ⟨⟨d.holes,r ∘ d.shell,p,se,pe,?_,?_,?_,?_,?_⟩⟩
  · rw [image_comp,d.outer,s.outer]
  · intro j k jk
    by_cases a : j = i
    · subst j
      rw [pi,pj jk.symm,eq k jk.symm]
      exact (s.away jk.symm).symm
    rw [pj a,eq j a]
    by_cases b : k = i
    · subst k; rw [pi]; exact s.away a
    rw [pj b,eq k b,image_comp,image_comp]
    exact s.separate (d.put_outside a).image_subset (d.put_outside b).image_subset
      (d.disjoint jk)
  · intro j
    by_cases a : j = i
    · subst j
      rw [pi]
      exact disjoint_left.mpr fun _ ⟨_,hz,e⟩ => e ▸ (s.exterior.maps (d.shell_outside i hz)).2
    rw [pj a,eq j a,image_comp,image_comp]
    exact s.separate (d.shell_outside i).image_subset
      ((image_mono inside_subset).trans (d.put_outside a).image_subset) (d.free j)
  · intro j
    by_cases a : j = i
    · subst j; rw [pi]; exact s.attach
    rw [pj a,eq j a]
    exact fun z h => congrArg r (d.join j z h)
  · apply Subset.antisymm (union_subset se.maps.image_subset
      (iUnion_subset fun j => ((pe j).maps.image_subset.trans inside_subset)))
    intro y hy
    by_cases a : y ∈ g '' (B i).piece.pts
    · exact Or.inr (mem_iUnion.mpr ⟨i,by rw [pi]; exact a⟩)
    obtain ⟨x,hx,rfl⟩ := s.exterior.onto ⟨hy,fun e => a (image_mono inside_subset e)⟩
    rcases d.cover.ge hx.1 with h | h
    · exact Or.inl (by rw [image_comp]; exact mem_image_of_mem _ h)
    obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp h
    by_cases ji : j = i
    · subst j
      have b : z ∈ bd4 (A i).piece.pts := ⟨hz,fun k => hx.2 ⟨z,k,rfl⟩⟩
      exact (a (image_mono edge_subset (s.images.le ⟨_,mem_image_of_mem _ b,rfl⟩))).elim
    exact Or.inr (mem_iUnion.mpr ⟨j,by rw [pj ji,eq j ji]; exact ⟨z,hz,rfl⟩⟩)

variable [Finite ι]

theorem replace (fill : FillingTheorem) (d : Diagram A u X) (i : ι)
    (eq : ∀ j, j ≠ i → B j = A j) : ∃ Y, Nonempty (Diagram B u Y) := by
  obtain ⟨Y,_,_,s⟩ := d.replace_one fill i (B i)
  exact ⟨Y,s.build eq⟩

theorem initial (h : Tubes handle handle u) :
    ∃ A : ι → Entry, ∃ X, Nonempty (Diagram A u X) := by
  obtain ⟨H,e⟩ := model_handle
  have m : Marking H id := by
    unfold Marking
    rw [e,standard_shapes.handleFace]
    exact .id _
  let T : Entry := ⟨H,by unfold Body.Compact; rw [e]; exact standard_shapes.handleCpt,id,m⟩
  have e : T.piece.pts = handle := e
  refine ⟨fun _ => T,H,⟨⟨h,id,u,?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · exact IsEmb.incl (drill_subset.trans e.ge)
  · intro i
    change IsEmb (u i) T.piece.pts (int4 T.piece.pts)
    rw [e]
    exact h.emb i
  · change id '' seam = bd4 T.piece.pts
    rw [e,image_id,standard_shapes.handleFace]
  · rw [e]
    exact h.disjoint
  · intro i
    rw [e,image_id]
    exact disjoint_left.mpr fun _ a => (mem_drill.mp a).2 i
  · exact fun _ _ _ => rfl
  · change id '' shellSet u ∪ (⋃ i, u i '' T.piece.pts) = T.piece.pts
    rw [e,image_id,union_comm]
    exact h.cover standard_shapes.handleCpt

end Diagram

theorem realize_subset (fill : FillingTheorem) (A : ι → Entry)
    (h : Tubes handle handle u) {s : Set ι} (hs : s.Finite) [Finite ι] :
    ∃ B : ι → Entry, EqOn B A s ∧ ∃ X, Nonempty (Diagram B u X) := by
  classical
  induction s,hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨B,r⟩ := Diagram.initial h
    exact ⟨B,fun _ x => x.elim,r⟩
  | @insert i s _ _ ih =>
    obtain ⟨B,e,X,⟨d⟩⟩ := ih
    let C := fun j => if j = i then A j else B j
    have f (j) (hj : j ≠ i) : C j = B j := ite_eq_right hj
    refine ⟨C,?_,d.replace fill i f⟩
    intro j hj
    by_cases a : j = i
    · exact ite_eq_left a
    exact (f j a).trans (e (hj.resolve_left a))

/-- Every finite system of disjoint holes admits a simultaneous marked
filling. Only ordinary gluing of a single pair of boundaries is used. -/
theorem realize [Finite ι] (fill : FillingTheorem) (A : ι → Entry)
    (h : Tubes handle handle u) : ∃ X, Nonempty (Diagram A u X) := by
  obtain ⟨B,e,r⟩ := realize_subset fill A h finite_univ
  have : B = A := funext fun _ => e (mem_univ _)
  exact this ▸ r

end Brunnian.Marked
