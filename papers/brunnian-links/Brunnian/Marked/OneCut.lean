module

public import Brunnian.Marked.Splice
public import Brunnian.Partner.Seam

/-! # The shell map for a single substitution -/

@[expose] public section
noncomputable section
namespace Brunnian.Marked

open Set Function Partner

theorem split_cut {X A B S D : Region} (s : Decomposition X A B S)
    (h : Disjoint A D) : X \ D = A ∪ (B \ D) := by
  ext x
  constructor
  · intro hx
    exact (s.cover.ge hx.1).elim Or.inl (fun b => Or.inr ⟨b,hx.2⟩)
  · rintro (a | a)
    · exact ⟨s.subL a,disjoint_left.mp h a⟩
    exact ⟨s.subR a.1,a.2⟩

/-- Gluing with prescribed holes on both sides of the comparison. -/
theorem attach_diff (b : SupportedBoundaryGerm)
    {X A B S Y A' B' S' C D D' : Region}
    (s : Decomposition X A B S) (t : Decomposition Y A' B' S')
    (c : IsCompact C) (ac : Disjoint A C) (dc : D ⊆ C) (ad : Disjoint A' D')
    {f g : V → V} (hf : IsDiff f A A') (hg : IsDiff g (B \ D) (B' \ D'))
    (e : f '' S = S') (a : EqOn f g S) :
    ∃ p, IsDiff p (X \ D) (Y \ D') ∧ EqOn p f A ∧ EqOn p g ((C \ D) ∩ X) := by
  obtain ⟨p,hp,pf,pg,im⟩ := Decomposition.attach b s t c ac dc hf.toIsEmb
    (emb_target hg.toIsEmb sdiff_subset) e a
  refine ⟨p,hp.on_image Subset.rfl ?_,pf,pg⟩
  rw [split_cut s (ac.mono_right dc),split_cut t ad,image_union,image_congr pf,
    hf.image,im,hg.image]

namespace Diagram

variable {ι κ : Type} {A : ι → Entry} {B : κ → Entry} {L : Layout ι} {M : Layout κ}
    {X : Four} {i : ι} (d : Diagram A L.holes X) (t : Diagram B M.holes (A i).piece)

theorem slot_face : d.shell '' (L.holes i '' seam) = d.put i '' bd4 (A i).piece.pts := by
  rw [← (A i).marking.image,← image_comp,← image_comp]
  exact image_congr (fun x hx => (d.join i x hx).symm)

variable [Finite κ]

theorem slot_shell :
    ∃ q, IsDiff q ((L.holes i '' handle) \ L.holes i '' solids (int4 handle) M.holes)
        ((d.put i '' (A i).piece.pts) \ d.put i '' int4 t.filled) ∧
      EqOn (q ∘ L.holes i) (d.put i ∘ t.shell) (shellSet M.holes) := by
  have l := (L.tubes.emb i).onto_image.sdiff M.open_cut (by rfl)
  change IsDiff (L.holes i) (shellSet M.holes)
    ((L.holes i '' handle) \ L.holes i '' solids (int4 handle) M.holes) at l
  have a := (d.putEmb i).onto_image.sdiff
    ((inside_subset (n := 4)).trans (t.inside.trans inside_subset)) (by rfl)
  have b := t.shellEmb.on_image Subset.rfl t.exterior
  obtain ⟨r,hr,rl,_⟩ := l.inverse_exists
  exact ⟨_,a.comp (b.comp hr),fun _ hx => congrArg (d.put i ∘ t.shell) (rl hx)⟩

variable [Finite ι]

theorem expand_outer (b : SupportedBoundaryGerm) (mark : EqOn ((A i).mark ∘ t.shell) id seam) :
    ∃ p, IsDiff p (shellSet (L.expand i M).holes) (d.rest i \ d.put i '' int4 t.filled) ∧
      EqOn p d.shell (shellSet L.holes) ∧
      ∀ j x, x ∈ seam → p ((L.expand i M).holes (.inl j) x) =
        d.put i (t.shell (M.holes j x)) := by
  obtain ⟨q,hq,eq⟩ := d.slot_shell t
  have cs := (M.tubes.compact standard_shapes.handleCpt).image_of_continuousOn
    ((L.tubes.emb i).smooth.continuousOn.mono M.tubes.solids_sub)
  have sub : solids (int4 handle) M.holes ⊆ solids handle M.holes :=
    iUnion_mono fun _ => image_mono inside_subset
  have dis := (d.free i).mono_right (image_mono ((inside_subset (n := 4)).trans t.inside))
  have matchFace : EqOn d.shell q (L.holes i '' seam) := by
    rintro _ ⟨z,hz,rfl⟩
    have h := d.join i _ (t.boundary.maps hz)
    rw [show (A i).mark (t.shell z) = z from mark hz] at h
    exact h.symm.trans (eq (outer_in M.tubes hz)).symm
  obtain ⟨p,hp,pf,pq⟩ := attach_diff b (L.split_at i) (d.split_at i) cs (L.protect i M)
    (image_mono sub) dis d.shellEmb.onto_image hq d.slot_face matchFace
  rw [← L.expand_shell] at hp
  refine ⟨p,hp,pf,?_⟩
  intro j x hx
  have hx' := (standard_shapes.handleFace.ge hx).1
  have k := inner_in (L.expand i M).tubes (.inl j) (mem_image_of_mem _ hx)
  rw [L.expand_shell,L.expand_left i M j hx'] at k
  rw [L.expand_left i M j hx']
  have m : M.holes j x ∈ solids handle M.holes := mem_iUnion.mpr ⟨j,x,hx',rfl⟩
  exact (pq ⟨⟨mem_image_of_mem _ m,k.2⟩,k.1⟩).trans
    (eq (inner_in M.tubes j (mem_image_of_mem _ hx)))

end Diagram
end Brunnian.Marked
