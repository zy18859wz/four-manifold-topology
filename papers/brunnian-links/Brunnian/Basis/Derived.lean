module

public import Brunnian.Basis.Collars
public import Brunnian.Geometry.Reassembly

/-!
# Ball displacement and relative extension on a split manifold

Ball displacement needs room in the complement of a family of solid
tubes. Boundary detects that room even for an arbitrary disjoint family.
When gluing two halves of a closed manifold, the prescribed map on the
first half can be retained on that entire half.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

namespace Basis

theorem room (std : HandleFacts) {X : Four} (hX : X.Closed)
    {ι : Type} [Finite ι] {u : ι → V → V} (t : Tubes handle X.pts u) :
    ((solids handle u)ᶜ ∩ X.pts).Nonempty := by
  by_contra h
  have he : solids handle u = X.pts :=
    Subset.antisymm t.solids_sub (fun x hx => by_contra fun hn => h ⟨x,hn,hx⟩)
  obtain ⟨i,_⟩ := mem_iUnion.mp (show X.base.val ∈ solids handle u from he.ge X.base.property)
  obtain ⟨H,hH⟩ := std.model
  obtain ⟨D,_,hD,_⟩ := std.seamIso hH
  rw [hH] at hD
  have hb : u i D.base ∈ bd4 (solids handle u) := by
    rw [t.boundary std.compact]
    exact mem_iUnion.mpr ⟨i,D.base,hD.le D.base.property,rfl⟩
  rw [he,show bd4 X.pts = ∅ from hX.2] at hb
  exact hb

theorem offTubes (std : HandleFacts) (m : BallMotion) : OffTubes := by
  intro X hX ι _ u t c hc
  have empty : Tubes cap X.pts (fun _ : Empty => id) :=
    ⟨fun i => i.elim,fun i => i.elim⟩
  obtain ⟨g,hg,_,he⟩ := m hX empty hc (fun i => i.elim)
    ((solids handle u)ᶜ) (t.compact std.compact).isClosed.isOpen_compl (room std hX t)
    (fun i => i.elim)
  refine ⟨g,hg,fun i => ?_⟩
  rw [image_comp]
  exact disjoint_left.mpr (fun _ hx hi => he hx (mem_iUnion.mpr ⟨i,hi⟩))

end Basis

namespace Morse

variable {X Y A B C D : Four} {f g : V → V}

theorem Split.outside (s : Split X A B) : X.pts \ int4 A.pts = B.pts := by
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    rcases s.cover.ge hx with ha | hb
    · exact (s.overlap.ge ⟨ha,hn⟩).2
    exact hb
  · intro hb
    exact ⟨s.cover.le (Or.inr hb),fun hi => (s.overlap.le ⟨hi.1,hb⟩).2 hi⟩

/-- Glue while retaining the exact prescribed map on the first half. -/
theorem relative_glue (p : RelativePaste) (s : Split X A B) (t : Split Y C D)
    (hf : IsDiff f A.pts C.pts) (hg : IsDiff g B.pts D.pts) (he : EqOn f g (bd4 A.pts)) :
    ∃ h, IsDiff h X.pts Y.pts ∧ EqOn h f A.pts := by
  have ha : A.pts ⊆ X.pts := fun _ hx => s.cover.le (Or.inl hx)
  have hc : C.pts ⊆ Y.pts := fun _ hx => t.cover.le (Or.inl hx)
  have hd : IsDiff g (X.pts \ id '' int4 A.pts) (Y.pts \ f '' int4 A.pts) := by
    rw [image_id,show f '' int4 A.pts = int4 C.pts from hf.image_inside 4,
      s.outside,t.outside]
    exact hg
  exact p.full s.closed t.closed A.manifold s.compact₁ (IsEmb.incl ha)
    (hf.toIsEmb.restrict Subset.rfl (fun _ h => hc (hf.maps h))) hd (fun _ h => (he h).symm)

theorem glue (p : RelativePaste) (s : Split X A B) (t : Split Y C D)
    (hf : IsDiff f A.pts C.pts) (hg : IsDiff g B.pts D.pts) (he : EqOn f g (bd4 A.pts)) :
    Diffeomorphic X.pts Y.pts := by
  obtain ⟨h,hh,_⟩ := relative_glue p s t hf hg he
  exact ⟨h,hh⟩

/-- A prescribed map on the first half extends across the second one
whenever every boundary diffeomorphism of that second half extends. -/
theorem extend_half (p : RelativePaste) (s : Split X A B) (t : Split Y C D)
    (hf : IsDiff f A.pts C.pts) (hBD : Diffeomorphic B.pts D.pts)
    (hB : BoundaryExtends B.pts) :
    ∃ h, IsDiff h X.pts Y.pts ∧ EqOn h f A.pts := by
  obtain ⟨g,hg⟩ := hBD
  obtain ⟨k,hk,_,hgk⟩ := hg.inverse_exists
  have h' : IsDiff f (bd4 B.pts) (bd4 D.pts) := by
    rw [← s.common,← t.common]
    exact hf.on_edge 4
  obtain ⟨u,hu,he⟩ := hB (k ∘ f) ((hk.on_edge 4).comp h')
  refine relative_glue p s t hf (hg.comp hu) ?_
  rw [s.common]
  exact fun _ hx => ((congrArg g (he hx)).trans (hgk (edge_subset (h'.maps hx)))).symm

end Morse
end Brunnian
