module

public import Brunnian.Partner.Product
public import Brunnian.Geometry.Surgery

/-!
# Two-knots with normal coordinates

The tube is a full embedding of the product D² × S². Its zero section
determines the actual knot. The boundary of its compact exterior inherits
the inverse of the chosen tube coordinates.
-/

@[expose] public section

noncomputable section

namespace Brunnian.KnotUnits

open Set

/-- Tubular data in a four-manifold. Applications use a closed ambient
manifold. No fundamental group or unknotting hypothesis is imposed. -/
structure Tubed (M : Four) where
  tube : V → V
  emb : IsEmb tube cap M.pts
  ext : Four
  extPts : ext.pts = M.pts \ tube '' int4 cap
  compact : ext.Compact
  boundary : bd4 ext.pts = tube '' seam

theorem seam_subset_cap : seam ⊆ cap :=
  fun _ h => ⟨h.1, le_of_eq h.2.1, h.2.2⟩

theorem seam_subset_handle : seam ⊆ handle :=
  fun _ h => ⟨h.1, h.2.1, le_of_eq h.2.2⟩

theorem belt_subset_cap : belt ⊆ cap := fun _ h => h.1

namespace Tubed

variable {M : Four} (K : Tubed M)

/-- The underlying sphere as a subset of the ambient manifold. -/
def knot : Region := K.tube '' belt

/-- Literal open complement. There is no quotient by markings. -/
def complement : Region := M.pts \ K.knot

theorem knot_subset : K.knot ⊆ M.pts :=
  (image_mono belt_subset_cap).trans K.emb.maps.image_subset

theorem exterior_subset : K.ext.pts ⊆ M.pts := by
  rw [K.extPts]
  exact sdiff_subset

theorem tube_face : IsDiff K.tube seam (bd4 K.ext.pts) := by
  rw [K.boundary]
  exact K.emb.onto_image.restrict_image seam_subset_cap

theorem boundary_model : Diffeomorphic (bd4 K.ext.pts) seam :=
  Diffeomorphic.symm ⟨_, K.tube_face⟩

/-- The canonical marking of the exterior from the fixed normal coordinates. -/
def mark : V → V := K.tube_face.inverse_exists.choose

theorem marking : Marking K.ext K.mark := K.tube_face.inverse_exists.choose_spec.1

theorem mark_tube {z : V} (hz : z ∈ seam) : K.mark (K.tube z) = z :=
  K.tube_face.inverse_exists.choose_spec.2.1 hz

theorem tube_mark {x : V} (hx : x ∈ bd4 K.ext.pts) : K.tube (K.mark x) = x :=
  K.tube_face.inverse_exists.choose_spec.2.2 hx

/-- Both smooth compact pieces, with their common face, are specified by the tube. -/
theorem decomposition :
    K.ext.pts ∪ K.tube '' cap = M.pts ∧
    K.ext.pts ∩ K.tube '' cap = K.tube '' bd4 cap := by
  constructor
  · refine Subset.antisymm (union_subset K.exterior_subset K.emb.maps.image_subset) ?_
    intro x hx
    by_cases h : x ∈ K.tube '' int4 cap
    · exact Or.inr (image_mono inside_subset h)
    · exact Or.inl (K.extPts.symm ▸ (show x ∈ M.pts \ K.tube '' int4 cap from ⟨hx, h⟩))
  · rw [K.extPts]
    ext x
    constructor
    · rintro ⟨⟨_, hn⟩, z, hz, rfl⟩
      exact ⟨z, ⟨hz, fun h => hn ⟨z, h, rfl⟩⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
      refine ⟨⟨K.emb.maps hz, ?_⟩, z, hz, rfl⟩
      rintro ⟨w, hw, he⟩
      exact hn (K.emb.inj (inside_subset hw) hz he ▸ hw)

end Tubed
end Brunnian.KnotUnits
