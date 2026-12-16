module

public import Brunnian.Marked.Nested

/-!
# Exposing a single slot in a finite filling

Delete all entries except one. The remaining ambient manifold has that
entry in its interior and the original shell as the other side of its
boundary. We compute this decomposition both in the model and in an
arbitrary marked filling.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Marked

open Set Function Partner

variable {ι : Type} {S : ι → Region} {X : Region}

abbrev Others (i : ι) := {j : ι // j ≠ i}

def remaining (S : ι → Region) (i : ι) := ⋃ j : Others i, S j.val

theorem restrict_pieces (s : Pieces S) (i : ι) : Pieces (fun j : Others i => S j.val) :=
  ⟨fun j => s.compact j.val,fun _ _ h => s.disjoint (Subtype.val_injective.ne h)⟩

theorem one_union (S : ι → Region) (i : ι) : (⋃ j, S j) = remaining S i ∪ S i := by
  ext x
  constructor
  · intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    by_cases e : j = i
    · exact Or.inr (e ▸ hj)
    exact Or.inl (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)
  · rintro (h | h)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨j.val,hj⟩
    exact mem_iUnion.mpr ⟨i,h⟩

variable [Finite ι]

theorem split_one (s : Pieces S) (m : ManifoldDim 4 X) (a : ∀ i, ManifoldDim 4 (S i))
    (sub : ∀ i, S i ⊆ int4 X) (i : ι) :
    Decomposition (X \ int4 (remaining S i)) (X \ int4 (⋃ j, S j)) (S i) (bd4 (S i)) := by
  have other := restrict_pieces s i
  have c := complement m (other.manifold (fun j => a j.val)) other.total.isClosed
    (iUnion_subset fun j => sub j.val)
  have k : S i ⊆ int4 (X \ int4 (remaining S i)) := by
    intro x hx
    refine c.2 ⟨sub i hx,?_⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact j.property (s.index hj hx)
  have e : int4 (⋃ j, S j) = int4 (remaining S i) ∪ int4 (S i) := by
    rw [s.interior,remaining,other.interior]
    exact one_union (fun j => int4 (S j)) i
  rw [e,← sdiff_sdiff]
  exact (Decomposition.split c.1 (a i) (s.compact i) k).swap

namespace Layout

variable (L : Layout ι)

def rest (i : ι) := handle \ ⋃ j : Others i, L.holes j.val '' int4 handle

theorem split_at (i : ι) : Decomposition (L.rest i) (shellSet L.holes)
    (L.holes i '' handle) (L.holes i '' seam) := by
  let S := fun j => L.holes j '' handle
  have pc := L.tubes.pieces standard_shapes.handleCpt
  have s := split_one pc standard_shapes.handleMan
    (fun j => (L.tubes.emb j).onto_image.manifoldDim standard_shapes.handleMan)
    (fun j => (L.tubes.emb j).maps.image_subset) i
  have q : int4 (remaining S i) = ⋃ j : Others i, L.holes j.val '' int4 handle :=
    (restrict_pieces pc i).interior.trans (iUnion_congr fun j =>
      ((L.tubes.emb j.val).onto_image.image_inside 4).symm)
  have e : L.holes i '' seam = bd4 (L.holes i '' handle) := by
    rw [← standard_shapes.handleFace]
    exact (L.tubes.emb i).onto_image.image_edge 4
  rw [rest,← q,shellSet,L.tubes.drill_eq standard_shapes.handleCpt,e]
  exact s

end Layout

namespace Diagram

variable {A : ι → Entry} {u : ι → V → V} {Y : Four} (d : Diagram A u Y)

def rest (i : ι) := Y.pts \ ⋃ j : Others i, d.put j.val '' int4 (A j.val).piece.pts

theorem split_at (i : ι) : Decomposition (d.rest i) (d.shell '' shellSet u)
    (d.put i '' (A i).piece.pts) (d.put i '' bd4 (A i).piece.pts) := by
  let S := fun j => d.put j '' (A j).piece.pts
  have s := split_one d.pieces Y.manifold
    (fun j => (d.putEmb j).onto_image.manifoldDim (A j).piece.manifold)
    (fun j => (d.putEmb j).maps.image_subset) i
  have q : int4 (remaining S i) = ⋃ j : Others i, d.put j.val '' int4 (A j.val).piece.pts :=
    (restrict_pieces d.pieces i).interior.trans (iUnion_congr fun j =>
      ((d.putEmb j.val).onto_image.image_inside 4).symm)
  rw [rest,← q,d.exterior,show d.put i '' bd4 (A i).piece.pts =
    bd4 (d.put i '' (A i).piece.pts) from (d.putEmb i).onto_image.image_edge 4]
  exact s

end Diagram
end Brunnian.Marked
