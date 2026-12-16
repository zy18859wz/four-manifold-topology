module

public import Brunnian.Partner.Change
public import Brunnian.Partner.FiniteCut
public import Brunnian.Partner.Faces
public import Brunnian.Geometry.Reassembly

/-!
# Finite marked products

A summand records its boundary marking as an actual diffeomorphism.
The gluing diagram records parametrizations of every copy and of the
shell. The holes can initially be arbitrary disjoint embeddings of H.
The ordinary product in Section 2 uses the affine fiber balls developed
separately in this directory.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Marked

open Set Function Partner

/-- A compact connected smooth 4-manifold with a boundary marking. -/
structure Entry where
  piece : Four
  compact : piece.Compact
  mark : V → V
  marking : Marking piece mark

variable {ι κ : Type} {A : ι → Entry} {u : ι → V → V} {X : Four}

abbrev shellSet (u : ι → V → V) : Region := drill handle handle u

/-- A realization of the marked product in a connected smooth manifold.
The seam equations use the coordinates on the specified holes. -/
structure Diagram (A : ι → Entry) (u : ι → V → V) (X : Four) where
  holes : Tubes handle handle u
  shell : V → V
  put : ι → V → V
  shellEmb : IsEmb shell (shellSet u) X.pts
  putEmb : ∀ i, IsEmb (put i) (A i).piece.pts (int4 X.pts)
  outer : shell '' seam = bd4 X.pts
  disjoint : Pairwise (fun i j =>
    Disjoint (put i '' (A i).piece.pts) (put j '' (A j).piece.pts))
  free : ∀ i, Disjoint (shell '' shellSet u) (put i '' int4 (A i).piece.pts)
  join : ∀ i z, z ∈ bd4 (A i).piece.pts → put i z = shell (u i ((A i).mark z))
  cover : shell '' shellSet u ∪ (⋃ i, put i '' (A i).piece.pts) = X.pts

theorem outer_in (h : Tubes handle handle u) : seam ⊆ shellSet u := by
  intro x hx
  have a := standard_shapes.handleFace.ge hx
  refine mem_drill.mpr ⟨a.1,?_⟩
  rintro i ⟨z,hz,rfl⟩
  exact a.2 ((h.emb i).maps hz.1)

theorem inner_in [Finite ι] (h : Tubes handle handle u) (i : ι) :
    u i '' seam ⊆ shellSet u := by
  rw [← standard_shapes.handleFace]
  exact h.face_in_drill standard_shapes.handleCpt i

namespace Diagram

variable (d : Diagram A u X)

def filled : Region := ⋃ i, d.put i '' (A i).piece.pts

theorem pieces : Pieces (fun i => d.put i '' (A i).piece.pts) :=
  ⟨fun i => (A i).compact.image_of_continuousOn (d.putEmb i).smooth.continuousOn,d.disjoint⟩

theorem inside : d.filled ⊆ int4 X.pts :=
  iUnion_subset fun i => (d.putEmb i).maps.image_subset

theorem put_in (i : ι) : MapsTo (d.put i) (A i).piece.pts d.filled :=
  fun _ h => mem_iUnion.mpr ⟨i,mem_image_of_mem _ h⟩

theorem boundary : IsDiff d.shell seam (bd4 X.pts) :=
  d.shellEmb.on_image (outer_in d.holes) d.outer

/-- The outer marking can be prescribed if the product is a handle. -/
theorem standardize (extend : HandleExtension) (h : Diffeomorphic X.pts handle) :
    ∃ p, IsDiff p X.pts handle ∧ EqOn (p ∘ d.shell) id seam := by
  obtain ⟨f,hf⟩ := h
  have t : IsDiff (f ∘ d.shell) seam seam :=
    ((hf.toIsEmb.on_image edge_subset
      ((hf.image_edge 4).trans standard_shapes.handleFace))).comp d.boundary
  obtain ⟨g,hg,gl,_⟩ := t.inverse_exists
  obtain ⟨k,hk,ke⟩ := extend g hg
  exact ⟨k ∘ f,hk.comp hf,fun _ h => (ke (t.maps h)).trans (gl h)⟩

variable [Finite ι]

include d in
theorem compact : X.Compact := by
  unfold Body.Compact
  rw [← d.cover]
  have h := d.holes.compact_exterior standard_shapes.handleMan standard_shapes.handleCpt
  exact (h.image_of_continuousOn d.shellEmb.smooth.continuousOn).union d.pieces.total

theorem manifold : ManifoldDim 4 d.filled :=
  d.pieces.manifold (fun i => (d.putEmb i).onto_image.manifoldDim (A i).piece.manifold)

theorem interior : int4 d.filled = ⋃ i, d.put i '' int4 (A i).piece.pts :=
  d.pieces.interior.trans (iUnion_congr fun i => ((d.putEmb i).onto_image.image_inside 4).symm)

theorem faces : bd4 d.filled = ⋃ i, d.put i '' bd4 (A i).piece.pts :=
  d.pieces.boundary.trans (iUnion_congr fun i => ((d.putEmb i).onto_image.image_edge 4).symm)

theorem exterior : d.shell '' shellSet u = X.pts \ int4 d.filled := by
  rw [d.interior]
  refine Subset.antisymm (fun _ h => ⟨d.shellEmb.maps.image_subset h,?_⟩) ?_
  · intro k
    obtain ⟨i,hi⟩ := mem_iUnion.mp k
    exact disjoint_left.mp (d.free i) h hi
  · intro y hy
    rcases d.cover.ge hy.1 with h | h
    · exact h
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp h
    have b : z ∈ bd4 (A i).piece.pts :=
      ⟨hz,fun z' => hy.2 (mem_iUnion.mpr ⟨i,z,z',rfl⟩)⟩
    exact ⟨_,inner_in d.holes i (mem_image_of_mem _ ((A i).marking.maps b)),
      (d.join i z b).symm⟩

theorem split : Decomposition X.pts d.filled (d.shell '' shellSet u) (bd4 d.filled) := by
  rw [d.exterior]
  exact Decomposition.split X.manifold d.manifold d.pieces.total d.inside

/-- The outer parametrization induces the canonical marking of the product. -/
def entry : Entry where
  piece := X
  compact := d.compact
  mark := d.boundary.inverse_exists.choose
  marking := d.boundary.inverse_exists.choose_spec.1

theorem mark_shell : EqOn (d.entry.mark ∘ d.shell) id seam :=
  fun _ h => d.boundary.inverse_exists.choose_spec.2.1 h

end Diagram
end Brunnian.Marked
