module

public import Brunnian.StandardDisk.Exterior

/-!
# Automatic compactness and path connectedness

The topology of the sharp exterior can be read from any one of the
explicitly constructed roundings. Every space homeomorphic to the
sharp exterior inherits both properties.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function
open Appendix (E)

variable {m : ℕ} {L : Link m} {u : Fin m → E 4 → E 4}
    {D F : Set (E 4)}

theorem homeo_properties (e : D ≃ₜ F) (c : IsCompact D) (p : IsPathConnected D) :
    IsCompact F ∧ IsPathConnected F := by
  let _ := isCompact_iff_compactSpace.mp c
  let _ := isPathConnected_iff_pathConnectedSpace.mp p
  exact ⟨isCompact_iff_compactSpace.mpr e.compactSpace,
    isPathConnected_iff_pathConnectedSpace.mpr e.pathConnectedSpace⟩

theorem Tubes.raw_properties (h : Tubes L u) : IsCompact (raw u) ∧ IsPathConnected (raw u) := by
  obtain ⟨D,r⟩ := h.exists_rounding
  obtain ⟨_,⟨e,_⟩,_⟩ := r.round
  exact homeo_properties e.symm r.compact r.connected

theorem Tubes.rounding_iff (h : Tubes L u) :
    Rounding (raw u) (corners u) D ↔
    D ⊆ raw u ∧ SmoothBoundary D ∧
    ∃ g : E 4 → E 4, (∃ e : raw u ≃ₜ D, ∀ x : raw u, g x.val = (e x).val) ∧
      DiffeomorphismOn g (_root_.interior (raw u)) (_root_.interior D) ∧
      DiffeomorphismOn g (raw u \ corners u) (D \ g '' corners u) := by
  refine ⟨fun r => ⟨r.subset,r.charts,r.round⟩,?_⟩
  rintro ⟨sub,c,g,⟨e,k⟩,i,o⟩
  obtain ⟨p,q⟩ := h.raw_properties
  obtain ⟨a,b⟩ := homeo_properties e p q
  exact ⟨a,b,sub,c,g,⟨e,k⟩,i,o⟩

/-- The tube and smoothing data suffice, without any topological
assumptions on the candidate exterior. -/
theorem Link.exterior_iff :
    L.Exterior D ↔ ∃ u, Tubes L u ∧ D ⊆ raw u ∧ SmoothBoundary D ∧
      ∃ g : E 4 → E 4, (∃ e : raw u ≃ₜ D, ∀ x : raw u, g x.val = (e x).val) ∧
        DiffeomorphismOn g (interior (raw u)) (interior D) ∧
        DiffeomorphismOn g (raw u \ corners u) (D \ g '' corners u) := by
  constructor
  · rintro ⟨u,h,r⟩
    exact ⟨u,h,h.rounding_iff.mp r⟩
  · rintro ⟨u,h,r⟩
    exact ⟨u,h,h.rounding_iff.mpr r⟩

theorem Tubes.same_sharp (a : Rounding (raw u) (corners u) D)
    (b : Rounding (raw u) (corners u) F) : Nonempty (D ≃ₜ F) := by
  obtain ⟨_,⟨e,_⟩,_⟩ := a.round
  obtain ⟨_,⟨f,_⟩,_⟩ := b.round
  exact ⟨e.symm.trans f⟩

end Brunnian.StandardDisk
