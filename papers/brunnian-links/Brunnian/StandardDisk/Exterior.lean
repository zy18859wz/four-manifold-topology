module

public import Brunnian.StandardDisk.Complement
public import Brunnian.StandardDisk.Rounding
public import Brunnian.Disk.Collars
public import Brunnian.Disk.Main

/-!
# Independence from all choices of tubes and rounding

For any smooth product tubes the ordinary Euclidean interior of the
drilled region is diffeomorphic to the open complement. The comparison
persists through all admissible smooth roundings.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function TopologicalSpace
open Appendix (E)
open StandardSphere (pad pad_disk)
open scoped ContDiff Manifold

variable {m k : ℕ} {L : Link m} {K : Link k} {u : Fin m → E 4 → E 4}
  {A C D F : Set (E 4)}

theorem Tubes.exists_rounding (h : Tubes L u) :
    ∃ D, Rounding (raw u) (corners u) D := by
  obtain ⟨v,c,hv⟩ := h.in_chart Relative.chart_plus
  obtain ⟨Z,r,_⟩ := Relative.standard_corner_rounding hv ∅ isCompact_empty (empty_subset _)
  have sub : pad 4 '' raw u ⊆ disk 4 := by
    rw [← pad_disk (by decide : 4 ≤ 10)]
    exact image_mono sdiff_subset
  obtain ⟨D,d,_⟩ := recover_rounding (c.chart.toIsEmb.on_image sub c.raw_image)
    h.corner_subset c.corners_image r
  exact ⟨D,d⟩

theorem Tubes.exterior (h : Tubes L u) : ∃ D, L.Exterior D := by
  obtain ⟨D,d⟩ := h.exists_rounding
  exact ⟨D,u,h,d⟩

theorem Tubes.raw_interior (h : Tubes L u) :
    Diffeomorphic (int4 (pad 4 '' raw u)) (Relative.openDisks L.coordinates) := by
  obtain ⟨v,c,hv⟩ := h.in_chart Relative.chart_plus
  have sub : pad 4 '' raw u ⊆ disk 4 := by
    rw [← pad_disk (by decide : 4 ≤ 10)]
    exact image_mono sdiff_subset
  have e := c.chart.toIsEmb.on_image sub c.raw_image
  have cmp : IsDiff (KnotUnits.Stereo.ball 1) (Relative.openDisks L.coordinates)
      (int4 Relative.plus \ ⋃ i, Relative.displayed (KnotUnits.Stereo.ball 1) L.coordinates i) := by
    have hi := c.chart.on_inside 4
    apply hi.toIsEmb.on_image sdiff_subset
    unfold Relative.displayed
    rw [hi.inj.image_sdiff,c.chart.inj.image_inter inside_subset
      (iUnion_subset L.coordinates_subset),hi.image,image_iUnion]
    ext x
    simp only [mem_sdiff,mem_inter_iff]
    tauto
  exact Diffeomorphic.trans ⟨_,e.on_inside 4⟩
    ((Relative.standard_disk_collars hv).1.trans (Diffeomorphic.symm ⟨_,cmp⟩))

theorem Tubes.interior (h : Tubes L u) :
    Nonempty (interiorDomain (raw u) ≃ₘ⟮𝓡 4,𝓡 4⟯ L.domain) :=
  ((interiorModel (by decide : 4 ≤ 10) _).diffeomorphic_iff L.complementModel).mp h.raw_interior

theorem Rounding.interior_diff (h : Rounding A C D) :
    Diffeomorphic (int4 (pad 4 '' A)) (int4 (pad 4 '' D)) := by
  let h4 : 4 ≤ 10 := by decide
  obtain ⟨g,_,d,_⟩ := h.round
  have e := ((Represents.canonical h4 g _).diff_iff h4 h4).mpr d
  rw [pad_interior h4,pad_interior h4] at e
  exact ⟨_,e⟩

theorem Link.Exterior.comparison (h : L.Exterior D) :
    Diffeomorphic (int4 (pad 4 '' D)) (Relative.openDisks L.coordinates) := by
  obtain ⟨u,hu,r⟩ := h
  exact r.interior_diff.symm.trans hu.raw_interior

theorem Link.Exterior.interior (h : L.Exterior D) :
    Nonempty (interiorDomain D ≃ₘ⟮𝓡 4,𝓡 4⟯ L.domain) :=
  ((interiorModel (by decide : 4 ≤ 10) _).diffeomorphic_iff L.complementModel).mp h.comparison

/-- Arbitrarily chosen compact exteriors on both sides. -/
theorem exterior_obstruction (h : ¬ Nonempty (L.domain ≃ₘ⟮𝓡 4,𝓡 4⟯ K.domain))
    (d : L.Exterior D) (f : K.Exterior F) :
    (¬ SmoothEquivalent D F) ∧ ¬ Nonempty (interiorDomain D ≃ₘ⟮𝓡 4,𝓡 4⟯ interiorDomain F) := by
  have e : ¬ Nonempty (interiorDomain D ≃ₘ⟮𝓡 4,𝓡 4⟯ interiorDomain F) := by
    rintro ⟨a⟩
    obtain ⟨b⟩ := d.interior
    obtain ⟨c⟩ := f.interior
    exact h ⟨(b.symm.trans a).trans c⟩
  exact ⟨fun g => e (g.interior (by decide)),e⟩

end Brunnian.StandardDisk
