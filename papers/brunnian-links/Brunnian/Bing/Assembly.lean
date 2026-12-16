module

public import Brunnian.Bing.Corners
public import Brunnian.Bing.Slices

/-!
# The two disjoint bodies and their boundaries

In the product chart, the piecewise surface is given by removing two
open disks and adding the circle times the diameter. In the round sphere,
it is the boundary of the attached radial balls. We identify these
formulas pointwise, including the attaching circles.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function Real KnotUnits

theorem cap_interior (face : bd4 cap = seam) {x : V} (hx : x ∈ cap) (hu : Round.u x < 1) :
    x ∈ int4 cap := by
  by_contra h
  have he : x ∈ seam := face ▸ (show x ∈ bd4 cap from ⟨hx,h⟩)
  exact hu.ne he.2.1

namespace Parameters

variable (P : Parameters) (D : Disks) (i : Fin 2)

abbrev central := P.bridge (P.θ i) (D.δ i)
abbrev front := P.radial (P.θ i) 1
abbrev back := P.radial (P.θ i) (-1)

def raw : Region := hull (P.front i) (P.back i) (P.central D i)
def rim : Region := boundary (P.front i) (P.back i) (P.central D i)
def joints : Region := corners (P.central D i)

theorem end_face {s : ℝ} (hs : s^2 = 1) :
    EndFace (meridianSphere (P.θ i)) (P.radial (P.θ i) s) (P.central D i) s := by
  have hd := P.radial_diff (P.θ i) hs
  refine ⟨hd.toIsEmb.restrict Subset.rfl (fun _ hx => (hd.maps hx).1),
    P.bridge_emb _ (D.chart i),?_,P.face_sub _ (D.chart i) hs⟩
  rw [hd.image]
  exact P.face_inter _ (D.chart i) hs

theorem attached :
    Attachment (meridianSphere (P.θ i)) (P.front i) (P.back i) (P.central D i) := by
  refine ⟨P.end_face D i (by norm_num),P.end_face D i (by norm_num),?_⟩
  rw [front,back,(P.radial_diff _ (s := 1) (by norm_num)).image,
    (P.radial_diff _ (s := -1) (by norm_num)).image]
  exact P.opposite_volumes _

theorem raw_compact : IsCompact (P.raw D i) := (P.attached D i).compact

theorem raw_in : P.raw D i ⊆ meridianSphere (P.θ i) := (P.attached D i).sub

theorem rim_in : P.rim D i ⊆ P.raw D i := boundary_sub _ _ _

theorem joints_in : P.joints D i ⊆ P.rim D i := corners_sub _ _ _

theorem raw_eq : P.raw D i = P.central D i '' bar ∪ P.volume (P.θ i) 1 ∪
    P.volume (P.θ i) (-1) := by
  rw [raw,hull,front,back,(P.radial_diff _ (s := 1) (by norm_num)).image,
    (P.radial_diff _ (s := -1) (by norm_num)).image]

theorem raw_apart : Pairwise fun i j => Disjoint (P.raw D i) (P.raw D j) := by
  intro i j hij
  have main : Disjoint (P.central D i '' bar) (P.raw D j) := by
    rw [P.raw_eq,disjoint_union_right,disjoint_union_right]
    have sub := (P.bridge_emb (P.θ i) (D.chart i)).maps.image_subset
    exact ⟨⟨P.bridge_disjoint D hij,((P.separated hij.symm 1).symm.mono_left sub)⟩,
      (P.separated hij.symm (-1)).symm.mono_left sub⟩
  rw [P.raw_eq,disjoint_union_left,disjoint_union_left]
  exact ⟨⟨main,(P.separated hij _).mono_right (P.raw_in D j)⟩,
    (P.separated hij _).mono_right (P.raw_in D j)⟩

/-- One parallel copy with the interior of its attaching disk deleted. -/
def punctured (s : ℝ) : Region :=
  ray (P.θ i) (s*P.a) '' (belt \ D.δ i '' openDisk)

/-- The circle on the core sphere swept over the straight diameter. -/
def annulus : Region := {x | ∃ t ∈ Icc (-1:ℝ) 1, ∃ p ∈ sphere 1,
  ray (P.θ i) (P.a*t) (D.δ i p) = x}

def pattern : Region := P.punctured D i 1 ∪ P.punctured D i (-1) ∪ P.annulus D i

theorem punctured_image {s : ℝ} (hs : s^2 = 1) :
    Round.k '' P.punctured D i s = P.radial (P.θ i) s '' sphere 2 \
      (P.central D i ∘ panel s) '' openDisk := by
  have ht : (s*P.a)^2 ≤ 1 := by rw [mul_pow,hs,one_mul]; exact P.a_sq.le
  have hd : openDisk ⊆ disk 2 := fun _ h => h.1
  have he := (P.face_eq (P.θ i) (D.δ i) s).mono hd
  rw [punctured,← image_comp,P.radial_boundary _ hs,central,image_congr he,image_comp (sheet (P.θ i) (s*P.a))]
  exact (sheet_emb ht (P.θ i)).inj.image_sdiff_subset
    ((image_mono hd).trans (D.chart i).maps.image_subset)

theorem annulus_image : Round.k '' P.annulus D i = P.central D i '' lateral := by
  ext x
  constructor
  · rintro ⟨_,⟨t,ht,p,hp,rfl⟩,rfl⟩
    exact ⟨panel t p,⟨t,ht,p,hp,rfl⟩,
      P.bridge_panel _ _ _ (sphere_disk_subset 1 hp)⟩
  · rintro ⟨_,⟨t,ht,p,hp,rfl⟩,rfl⟩
    exact ⟨_,⟨t,ht,p,hp,rfl⟩,(P.bridge_panel _ _ _ (sphere_disk_subset 1 hp)).symm⟩

theorem pattern_image : Round.k '' P.pattern D i = P.rim D i := by
  rw [pattern,image_union,image_union,P.punctured_image _ _ (s := 1) (by norm_num),
    P.punctured_image _ _ (s := -1) (by norm_num),P.annulus_image]
  rfl

theorem pattern_inside (face : bd4 cap = seam) : P.pattern D i ⊆ int4 cap := by
  have side {s : ℝ} (hs : s^2 = 1) : P.punctured D i s ⊆ int4 cap := by
    rintro _ ⟨p,hp,rfl⟩
    have ht : (s*P.a)^2 < 1 := by rw [mul_pow,hs,one_mul]; exact P.a_sq
    exact cap_interior face (ray_cap hp.1 ht.le _) (by rw [u_ray]; exact ht)
  refine union_subset (union_subset (side (by norm_num)) (side (by norm_num))) ?_
  rintro _ ⟨t,ht,p,hp,rfl⟩
  exact cap_interior face (ray_cap ((D.chart i).maps (sphere_disk_subset 1 hp)) (P.small ht).le _)
    (by rw [u_ray];exact P.small ht)

theorem rim_inside (face : bd4 cap = seam) : P.rim D i ⊆ Round.k '' int4 cap := by
  rw [← P.pattern_image]
  exact image_mono (P.pattern_inside D i face)

theorem rim_clear (face : bd4 cap = seam) :
    Disjoint (P.rim D i) (Round.h '' handle) := by
  rw [(Round.handle_cut face).image]
  exact disjoint_left.mpr fun _ hx hy => hy.2 (P.rim_inside D i face hx)

end Parameters
end Brunnian.Bing
