module

public import Brunnian.Marked.OneCut

/-! # Substituting a product in one slot of a marked family -/

@[expose] public section
noncomputable section
namespace Brunnian.Marked.Diagram

open Set Function Partner

variable {ι κ : Type} [Finite ι] [Finite κ] {A : ι → Entry} {B : κ → Entry}
    {L : Layout ι} {M : Layout κ} {X : Four} {i : ι}
    (d : Diagram A L.holes X) (t : Diagram B M.holes (A i).piece)

/-- Expand one entry, keeping every unexpanded slot unchanged. -/
theorem substitute_one (b : SupportedBoundaryGerm)
    (mark : EqOn ((A i).mark ∘ t.shell) id seam) :
    ∃ w : Diagram (splice A i B) (L.expand i M).holes X, w.put = d.insertCopies t ∧
      EqOn w.shell d.shell (shellSet L.holes) := by
  obtain ⟨p,hp,e,f⟩ := d.expand_outer t b mark
  rw [d.insert_image t] at hp
  have em := emb_target hp.toIsEmb sdiff_subset
  refine ⟨⟨(L.expand i M).tubes,p,d.insertCopies t,em,d.insert_emb t,?_,d.insert_disjoint t,
    ?_,?_,?_⟩,rfl,e⟩
  · exact (image_congr (e.mono (outer_in L.tubes))).trans d.outer
  · intro z
    rw [hp.image]
    exact disjoint_left.mpr fun _ h k => h.2 (mem_iUnion.mpr ⟨z,k⟩)
  · rintro (j | j) x hx
    · exact (congrArg (d.put i) (t.join j x hx)).trans (f j _ ((B j).marking.maps hx)).symm
    · have hz := inner_in L.tubes j.val (mem_image_of_mem _ ((A j.val).marking.maps hx))
      exact (d.join j.val x hx).trans (e hz).symm
  · refine Subset.antisymm (union_subset em.maps.image_subset
      (iUnion_subset fun z => (d.insert_emb t z).maps.image_subset.trans inside_subset)) ?_
    intro x hx
    by_cases h : x ∈ ⋃ z, d.insertCopies t z '' int4 (splice A i B z).piece.pts
    · obtain ⟨z,hz⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨z,image_mono inside_subset hz⟩)
    exact Or.inl (hp.onto ⟨hx,h⟩)

end Brunnian.Marked.Diagram
