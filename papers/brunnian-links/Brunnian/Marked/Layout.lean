module

public import Brunnian.Marked.Diagram

/-!
# Positive affine coordinates for the fiber balls

Centers vary throughout the three-dimensional disk. The coordinates
are translations after multiplication by a strictly positive number.
The handle map is their exact product with the identity on the circle.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Marked

open Set Function Packing
open scoped ContDiff

def affine (c : V) (r : ℝ) (x : V) := c + r • x

/-- A translated and positively rescaled closed three-ball in the open
unit ball, with the specified affine coordinates. -/
structure Chart where
  center : V
  plane3 : center ∈ plane 3
  scale : ℝ
  positive : 0 < scale
  fits : MapsTo (affine center scale) (disk 3) (inside 3 (disk 3))

namespace Chart

variable (c : Chart)

def map : V → V := affine c.center c.scale
def tube : V → V := change 2 2 id c.map

theorem emb : IsEmb c.map (disk 3) (inside 3 (disk 3)) := by
  refine ⟨c.fits,.of_contDiff ?_,fun y => c.scale⁻¹ • (y - c.center),?_,.of_contDiff ?_⟩
  · unfold map affine; fun_prop
  · intro x _
    simp only [map,affine,add_sub_cancel_left,inv_smul_smul₀ c.positive.ne']
  · fun_prop

theorem inner : c.map '' disk 3 ⊆ inside 3 (disk 3) := c.emb.maps.image_subset

theorem to_plane : c.map '' disk 3 ⊆ plane 3 := fun _ hx => (c.inner hx).1.1

theorem tube_diff :
    IsDiff c.tube handle (prod 2 (sphere 1) (c.map '' disk 3)) := by
  rw [← prod_handle]
  exact change_diff (n := 3) (j := 3) (by decide) (by decide)
    (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1) c.to_plane (IsDiff.id _) c.emb.onto_image

theorem tube_emb : IsEmb c.tube handle (int4 handle) := by
  refine c.tube_diff.toIsEmb.restrict Subset.rfl ?_
  intro x hx
  have h := c.tube_diff.maps hx
  have a := c.inner h.2
  have b : c.tube x ∈ handle := prod_handle.le ⟨h.1,a.1⟩
  by_contra n
  have e := (prod_seam.ge (standard_shapes.handleFace.le ⟨b,n⟩)).2
  exact ((edge_disk 2).ge e).2 a

/-- The restriction to the 3-disk in a single fiber does not depend on
the circle coordinate. -/
theorem coordinates {x : V} (hx : x ∈ handle) :
    left 2 (c.tube x) = left 2 x ∧ right 2 (c.tube x) = c.map (right 2 x) :=
  ⟨fst_pair (fst_plane _ _),
    snd_pair (c.to_plane (mem_image_of_mem _ (prod_handle.ge hx).2)) (by decide)⟩

/-- A nested choice of balls has the composite affine coordinates. -/
def comp (d : Chart) : Chart where
  center := c.map d.center
  plane3 i hi := by simp [map,affine,c.plane3 i hi,d.plane3 i hi]
  scale := c.scale * d.scale
  positive := mul_pos c.positive d.positive
  fits x hx := by
    have h := c.fits (d.fits hx).1
    simpa only [map,affine,smul_add,smul_smul,add_assoc] using h

theorem comp_map (d : Chart) : (c.comp d).map = c.map ∘ d.map := by
  funext x
  simp [map,comp,affine,smul_add,smul_smul,add_assoc]

theorem comp_tube (d : Chart) : EqOn (c.comp d).tube (c.tube ∘ d.tube) handle := by
  intro x hx
  obtain ⟨l,r⟩ := d.coordinates hx
  change pair 2 (left 2 x) ((c.comp d).map (right 2 x)) =
    pair 2 (left 2 (d.tube x)) (c.map (right 2 (d.tube x)))
  rw [l,r,comp_map,comp_apply]

end Chart

/-- The ordered finite arrangement of product holes used in the paper. -/
structure Layout (ι : Type) where
  chart : ι → Chart
  disjoint : Pairwise fun i j =>
    Disjoint ((chart i).map '' disk 3) ((chart j).map '' disk 3)

namespace Layout

variable {ι κ : Type} (L : Layout ι)

def holes (i : ι) := (L.chart i).tube

theorem tubes : Tubes handle handle L.holes := by
  refine ⟨fun i => (L.chart i).tube_emb,fun i j a => ?_⟩
  change Disjoint ((L.chart i).tube '' handle) ((L.chart j).tube '' handle)
  rw [(L.chart i).tube_diff.image,(L.chart j).tube_diff.image]
  exact disjoint_left.mpr fun _ h k => disjoint_left.mp (L.disjoint a) h.2 k.2

def reindex (e : κ ≃ ι) : Layout κ where
  chart := L.chart ∘ e
  disjoint := fun _ _ ne => L.disjoint (e.injective.ne ne)

end Layout
end Brunnian.Marked
