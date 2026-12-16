module

public import Brunnian.Units.Alexander
public import Brunnian.Geometry.SurgeryGroup
public import Brunnian.Partner.Annulus

/-!
# Open complements, interiors and compression

The open complement and the interior of the compact exterior are treated
as different subsets. The classical collar input below removes the punctured
tube from an open manifold by absorbing its radial end.
-/

@[expose] public section
noncomputable section

namespace Brunnian.KnotUnits

open Set Function

/-- Collar absorption in the interior of an arbitrary four-manifold.
The punctured product tube has radial end S¹ × S² × (0,1]. -/
def AbsorbOpenTube : Prop :=
  ∀ {X : Four} (u : V → V), IsEmb u cap (int4 X.pts) →
    Diffeomorphic (int4 X.pts \ u '' belt) (int4 X.pts \ u '' cap)

variable {M : Four}

theorem Tubed.interior_eq (K : Tubed M) (face : bd4 cap = seam) :
    int4 K.ext.pts = M.pts \ K.tube '' cap := by
  have h := K.decomposition.2
  rw [face, ← K.boundary] at h
  ext x
  constructor
  · intro hx
    refine ⟨K.exterior_subset hx.1, fun ht => ?_⟩
    have hn : x ∈ bd4 K.ext.pts := h ▸ (show x ∈ K.ext.pts ∩ K.tube '' cap from ⟨hx.1, ht⟩)
    exact hn.2 hx
  · rintro ⟨hx, hn⟩
    have he : x ∈ K.ext.pts := by
      rw [K.extPts]
      exact ⟨hx, fun hx' => hn (image_mono inside_subset hx')⟩
    by_contra hni
    have hp : x ∈ K.ext.pts ∩ K.tube '' cap := by
      rw [h]
      exact ⟨he, hni⟩
    exact hn hp.2

theorem Tubed.complement_interior (K : Tubed M) (c : AbsorbOpenTube)
    (face : bd4 cap = seam) (closed : M.Closed) :
    Diffeomorphic K.complement (int4 K.ext.pts) := by
  have h : int4 M.pts = M.pts := Body.int_eq_of_closed closed
  have hu : IsEmb K.tube cap (int4 M.pts) := by rw [h]; exact K.emb
  rw [K.interior_eq face]
  simpa only [h, complement, knot] using c K.tube hu

/-- The compression direction uses no essential-embedding theorem and needs
no boundary assumption on the source beyond being a smooth manifold. -/
theorem intoHandle_of_standard_interior (std : HandleFacts) (pr : ProductInputs)
    {A : Four} (h : Diffeomorphic (int4 A.pts) cylinder) : IntoHandle A := by
  obtain ⟨H, hH⟩ := std.model
  obtain ⟨I, _, r, hI, _, _, hr⟩ := pr.collar A
  obtain ⟨J, _, _, hJ, _⟩ := pr.collar H
  rw [hH] at hJ
  have hd : Diffeomorphic I.pts J.pts := by
    rw [hI, hJ]
    exact h.trans pr.openHandle.symm
  obtain ⟨e, _, he⟩ := Emb.of_diffeomorphic I J hd
  exact ⟨J, e.comp r, hJ ▸ Diffeomorphic.refl _, he.comp hr⟩

theorem cyclic_of_intoHandle (std : HandleFacts) (pr : ProductInputs)
    {A : Four} (h : IntoHandle A) : Nonempty (A.π ≃* Zed) := by
  obtain ⟨H, hH⟩ := std.model
  obtain ⟨J, e, _, hJ, _, he, _⟩ := pr.collar H
  obtain ⟨I, i, hd, hi⟩ := h
  have d : Diffeomorphic I.pts J.pts := by rw [hJ, hH]; exact hd
  obtain ⟨j, _, hj⟩ := Emb.of_diffeomorphic I J d
  obtain ⟨z⟩ := (std.seamIso hH).cyclic pr
  exact ⟨(((i.equiv hi).trans (j.equiv hj)).trans (e.equiv he)).trans z.symm⟩

end Brunnian.KnotUnits
