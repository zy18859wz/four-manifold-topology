module

public import Brunnian.Marked.JoinShells
public import Brunnian.Marked.Permutation

/-!
# Substitution and regrouping of arbitrary finite marked products

A composite marked filling with any finite number of inner entries at
each slot becomes a single product with the composite affine holes. The
actual embeddings of the inner pieces are unchanged in this operation.
Any other ordered configuration of the same entries is then compared
with it by the permutation theorem.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Marked

open Set Function Partner

variable {ι : Type} {κ : ι → Type} {A : ι → Entry} {B : ∀ i, κ i → Entry}
    {L : Layout ι} {M : ∀ i, Layout (κ i)} {X Y : Four} [Finite ι] [∀ i, Finite (κ i)]

namespace Diagram

variable (d : Diagram A L.holes X) (t : ∀ i, Diagram (B i) (M i).holes (A i).piece)

/-- The ambient manifold remains unchanged, and one can keep the entire
outer shell map and the full parametrizations of all innermost entries. -/
theorem substitute (b : SupportedBoundaryGerm)
    (matchOuter : ∀ i, EqOn ((A i).mark ∘ (t i).shell) id seam) :
    ∃ w : Diagram (flatten B) (L.nested M).holes X, w.put = d.copies t ∧
      EqOn w.shell d.shell (shellSet L.holes) := by
  obtain ⟨p,hp,e,f⟩ := d.join_shells t b matchOuter
  have he := emb_target hp.toIsEmb sdiff_subset
  have im := hp.image
  rw [d.omitted_eq t] at im
  refine ⟨⟨(L.nested M).tubes,p,d.copies t,he,d.copies_emb t,?_,d.copies_disjoint t,
    ?_,?_,?_⟩,rfl,e⟩
  · exact (image_congr (e.mono (outer_in L.tubes))).trans d.outer
  · intro z
    rw [im]
    exact disjoint_left.mpr fun _ a h => a.2 (mem_iUnion.mpr ⟨z,h⟩)
  · rintro ⟨i,j⟩ x hx
    exact (congrArg (d.put i) ((t i).join j x hx)).trans
      (f i j _ ((B i j).marking.maps hx)).symm
  · refine Subset.antisymm (union_subset he.maps.image_subset
      (iUnion_subset fun z => (d.copies_emb t z).maps.image_subset.trans inside_subset)) ?_
    intro x hx
    by_cases h : x ∈ d.omitted t
    · rw [d.omitted_eq t] at h
      obtain ⟨z,hz⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨z,image_mono inside_subset hz⟩)
    exact Or.inl (hp.onto ⟨hx,h⟩)

/-- Flatten, permute and move all the fiber balls, preserving the full
marked maps on each innermost entry and the exterior boundary map. -/
theorem regroup {ν : Type} {C : ν → Entry} {N : Layout ν} (b : SupportedBoundaryGerm)
    (motion : OrderedBalls) (matchOuter : ∀ i, EqOn ((A i).mark ∘ (t i).shell) id seam)
    (s : Diagram C N.holes Y) (e : (Σ i, κ i) ≃ ν) (same : ∀ z, C (e z) = flatten B z) :
    ∃ r, IsDiff r X.pts Y.pts ∧ EqOn (r ∘ d.shell) s.shell seam ∧
      ∀ i j, EqOn (r ∘ d.put i ∘ (t i).put j) (s.put (e ⟨i,j⟩)) (B i j).piece.pts := by
  obtain ⟨w,f,q⟩ := d.substitute t b matchOuter
  obtain ⟨r,hr,o,m⟩ := permutation b motion w s e same
  rw [f] at m
  exact ⟨r,hr,fun x hx => (congrArg r (q (outer_in L.tubes hx)).symm).trans (o hx),
    fun i j => m ⟨i,j⟩⟩

end Diagram

/-- The unconditionally compatible marking of a product is the inverse
of its outer shell parametrization. -/
theorem substitution (b : SupportedBoundaryGerm) {Z : ι → Four}
    (t : ∀ i, Diagram (B i) (M i).holes (Z i))
    (d : Diagram (fun i => (t i).entry) L.holes X) :
    ∃ w : Diagram (flatten B) (L.nested M).holes X,
      (∀ i j, w.put ⟨i,j⟩ = d.put i ∘ (t i).put j) ∧
      EqOn w.shell d.shell (shellSet L.holes) := by
  obtain ⟨w,e,q⟩ := d.substitute t b (fun i => (t i).mark_shell)
  exact ⟨w,fun i j => congrFun e ⟨i,j⟩,q⟩

end Brunnian.Marked
