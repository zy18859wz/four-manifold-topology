module

public import Brunnian.Marked.InnerShells
public import Brunnian.Partner.Seam

/-!
# Smooth shell coordinates for nested fillings

The old outer shell is kept fixed. In each inner shell the new holes
are reserved, and their open interiors omitted, before the map of that
shell is adjusted near its outer boundary.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Marked

open Set Function Partner

variable {ι : Type} {κ : ι → Type} {A : ι → Entry} {B : ∀ i, κ i → Entry}
    {L : Layout ι} {M : ∀ i, Layout (κ i)} {X : Four} [Finite ι]

theorem Layout.split (L : Layout ι) :
    Decomposition handle (shellSet L.holes) (solids handle L.holes)
      (bd4 (solids handle L.holes)) := by
  rw [shellSet,L.tubes.drill_eq standard_shapes.handleCpt]
  exact (Decomposition.split standard_shapes.handleMan
    (L.tubes.manifold standard_shapes.handleCpt standard_shapes.handleMan)
    (L.tubes.compact standard_shapes.handleCpt)
    (iUnion_subset fun i => (L.tubes.emb i).maps.image_subset)).swap

namespace Diagram

variable (d : Diagram A L.holes X) (t : ∀ i, Diagram (B i) (M i).holes (A i).piece)

theorem shell_faces : d.shell '' bd4 (solids handle L.holes) = bd4 d.filled := by
  rw [L.tubes.boundary standard_shapes.handleCpt,standard_shapes.handleFace,d.faces,
    solids,image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [← (A i).marking.image,← image_comp,← image_comp]
  exact image_congr (fun z hz => (d.join i z hz).symm)

theorem agree_outer {q : V → V}
    (matchOuter : ∀ i, EqOn ((A i).mark ∘ (t i).shell) id seam)
    (eq : ∀ i, EqOn (q ∘ L.holes i) (d.put i ∘ (t i).shell) (shellSet (M i).holes)) :
    EqOn d.shell q (bd4 (solids handle L.holes)) := by
  rw [L.tubes.boundary standard_shapes.handleCpt,standard_shapes.handleFace]
  intro y hy
  obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
  have h := d.join i _ ((t i).boundary.maps hx)
  rw [show (A i).mark ((t i).shell x) = x from matchOuter i hx] at h
  exact h.symm.trans (eq i (outer_in (M i).tubes hx)).symm

theorem shell_image {p : V → V} (e : EqOn p d.shell (shellSet L.holes))
    (im : p '' (solids handle L.holes \ solids (int4 handle) (L.nested M).holes) =
      d.filled \ d.omitted t) :
    p '' shellSet (L.nested M).holes = X.pts \ d.omitted t := by
  have cut : shellSet (L.nested M).holes = shellSet L.holes ∪
      (solids handle L.holes \ solids (int4 handle) (L.nested M).holes) := by
    ext x
    constructor
    · intro hx
      rcases L.split.cover.ge hx.1 with a | a
      · exact Or.inl a
      exact Or.inr ⟨a,hx.2⟩
    · rintro (a | a)
      · exact ⟨a.1,fun k => disjoint_left.mp (L.reserved M) a (L.omitted M k)⟩
      exact ⟨L.tubes.solids_sub a.1,a.2⟩
  rw [cut,image_union,im,image_congr e,d.exterior]
  ext x
  constructor
  · rintro (a | a)
    · exact ⟨a.1,fun k => a.2 (d.omitted_sub t k)⟩
    exact ⟨(d.inside a.1).1,a.2⟩
  · intro a
    by_cases h : x ∈ int4 d.filled
    · exact Or.inr ⟨h.1,a.2⟩
    exact Or.inl ⟨a.1,h⟩

variable [∀ i, Finite (κ i)]

/-- Smoothly join outer and inner shell coordinates. The result keeps
the prescribed outer shell and agrees exactly with each composite
coordinate on the new inner faces. -/
theorem join_shells (b : SupportedBoundaryGerm)
    (matchOuter : ∀ i, EqOn ((A i).mark ∘ (t i).shell) id seam) :
    ∃ p, IsDiff p (shellSet (L.nested M).holes) (X.pts \ d.omitted t) ∧
      EqOn p d.shell (shellSet L.holes) ∧
      ∀ i j, ∀ x ∈ seam, p ((L.nested M).holes ⟨i,j⟩ x) =
        d.put i ((t i).shell ((M i).holes j x)) := by
  obtain ⟨q,hq,eq⟩ := d.place_shells t
  have cs := (L.nested M).tubes.compact standard_shapes.handleCpt
  obtain ⟨p,hp,ep,pq,im⟩ := Decomposition.attach b L.split d.split.swap cs
    (L.reserved M) (L.omitted M) d.shellEmb.onto_image.toIsEmb (emb_target hq.toIsEmb sdiff_subset)
    d.shell_faces (d.agree_outer t matchOuter eq)
  change IsEmb p (shellSet (L.nested M).holes) X.pts at hp
  refine ⟨p,hp.on_image Subset.rfl (d.shell_image t ep (im.trans hq.image)),ep,?_⟩
  intro i j x hx
  have ax := (standard_shapes.handleFace.ge hx).1
  have mem := inner_in (L.nested M).tubes ⟨i,j⟩ (mem_image_of_mem _ hx)
  have hold : (L.nested M).holes ⟨i,j⟩ x ∈ solids handle (L.nested M).holes :=
    mem_iUnion.mpr ⟨⟨i,j⟩,x,ax,rfl⟩
  exact (pq ⟨⟨hold,mem.2⟩,mem.1⟩).trans ((congrArg q (L.nested_hole M i j ax)).trans
    (eq i (inner_in (M i).tubes j (mem_image_of_mem _ hx))))

end Diagram
end Brunnian.Marked
