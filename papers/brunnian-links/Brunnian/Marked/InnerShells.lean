module

public import Brunnian.Marked.Nested

/-!
# Coordinates in a simultaneous substitution

Each entry of an outer product may itself be a marked product. The
manifold occupied by the inner shells and the new family of summands are
described here before the inner and outer shell coordinates are joined.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Marked

open Set Function Partner

variable {ι : Type} {κ : ι → Type} {A : ι → Entry} {B : ∀ i, κ i → Entry}
    {L : Layout ι} {M : ∀ i, Layout (κ i)} {X : Four}

theorem subpieces {S T : ι → Region} (a : Pieces S)
    (h : ∀ i, IsCompact (T i)) (s : ∀ i, T i ⊆ S i) : Pieces T :=
  ⟨h,fun i j e => (a.disjoint e).mono (s i) (s j)⟩

namespace Diagram

variable (d : Diagram A L.holes X) (t : ∀ i, Diagram (B i) (M i).holes (A i).piece)

def copies (z : Σ i, κ i) := d.put z.1 ∘ (t z.1).put z.2

def omitted : Region := ⋃ i, d.put i '' int4 (t i).filled

theorem copies_emb (z : Σ i, κ i) :
    IsEmb (d.copies t z) (flatten B z).piece.pts (int4 X.pts) :=
  (d.putEmb z.1).comp (emb_region ((t z.1).putEmb z.2))

theorem copies_disjoint : Pairwise fun z w : Σ i, κ i =>
    Disjoint (d.copies t z '' (flatten B z).piece.pts) (d.copies t w '' (flatten B w).piece.pts) := by
  have h := nested_disjoint (S := fun i => (A i).piece.pts) (f := d.put)
    (T := fun i j => (t i).put j '' (B i j).piece.pts) d.disjoint (fun i => (d.putEmb i).inj)
    (fun i j => ((t i).putEmb j).maps.image_subset.trans inside_subset) (fun i => (t i).disjoint)
  intro z w ne
  rw [copies,copies,image_comp,image_comp]
  exact h ne

theorem omitted_sub [Finite ι] : d.omitted t ⊆ int4 d.filled := by
  rw [d.interior]
  exact iUnion_mono fun i => image_mono (inside_subset.trans (t i).inside)

variable [∀ i, Finite (κ i)]

theorem omitted_eq :
    d.omitted t = ⋃ z : Σ i, κ i, d.copies t z '' int4 (flatten B z).piece.pts := by
  refine Eq.trans ?_ (group_images d.put (fun i => (t i).put)
    (fun i j => int4 (B i j).piece.pts)).symm
  exact iUnion_congr fun i => congrArg (Set.image (d.put i)) (t i).interior

theorem shells :
    (⋃ i, d.put i '' ((t i).shell '' shellSet (M i).holes)) = d.filled \ d.omitted t := by
  refine Eq.trans ?_ (cut_union (f := d.put) (S := fun i => (A i).piece.pts)
    (T := fun i => int4 (t i).filled) d.disjoint (fun i => (d.putEmb i).inj)
    (fun i => inside_subset.trans ((t i).inside.trans inside_subset)))
  exact iUnion_congr fun i => congrArg (Set.image (d.put i)) (t i).exterior

variable [Finite ι]

/-- All disjoint inner shells together, with their maps agreeing with
the given coordinates in every original summand. -/
theorem place_shells :
    ∃ q, IsDiff q (solids handle L.holes \ solids (int4 handle) (L.nested M).holes)
      (d.filled \ d.omitted t) ∧
      ∀ i, EqOn (q ∘ L.holes i) (d.put i ∘ (t i).shell) (shellSet (M i).holes) := by
  have cs (i) : IsCompact (shellSet (M i).holes) :=
    (M i).tubes.compact_exterior standard_shapes.handleMan standard_shapes.handleCpt
  have src : Pieces (fun i => L.holes i '' shellSet (M i).holes) :=
    subpieces (L.tubes.pieces standard_shapes.handleCpt)
      (fun i => (cs i).image_of_continuousOn ((L.tubes.emb i).smooth.continuousOn.mono drill_subset))
      (fun _ => image_mono drill_subset)
  have dst : Pieces (fun i => d.put i '' ((t i).shell '' shellSet (M i).holes)) :=
    subpieces d.pieces
      (fun i => ((cs i).image_of_continuousOn (t i).shellEmb.smooth.continuousOn).image_of_continuousOn
        ((d.putEmb i).smooth.continuousOn.mono (t i).shellEmb.maps.image_subset))
      (fun i => image_mono (t i).shellEmb.maps.image_subset)
  choose l hl ls _ using fun i => ((L.tubes.emb i).onto_image.restrict_image
    (show shellSet (M i).holes ⊆ handle from drill_subset)).inverse_exists
  obtain ⟨q,hq,eq⟩ := src.glue dst (fun i => ((d.putEmb i).onto_image.restrict_image
    (t i).shellEmb.maps.image_subset).comp ((t i).shellEmb.onto_image.comp (hl i)))
  rw [L.shells M,d.shells t] at hq
  exact ⟨q,hq,fun i x hx => (eq i (mem_image_of_mem _ hx)).trans
    (congrArg (d.put i ∘ (t i).shell) (ls i hx))⟩

end Diagram
end Brunnian.Marked
