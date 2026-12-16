module

public import Brunnian.StandardDisk.Near
public import Brunnian.StandardDisk.Exterior
public import Brunnian.Relative.CommonPattern

/-!
# Matching the compact exteriors

The replacement carries the original product tubes to those used
for the new link. Conjugating by the rounding homeomorphisms matches
the two actual compact exteriors.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function KnotUnits
open Appendix (E)
open StandardSphere (pad pad_embedding)
open Relative.Uniform

variable {m : ℕ} {U L : Link m} {c : Relative.StandardChart U.coordinates}
    {T : Pattern c} {Z : Four} {M : Four} {J : Tubed M} {w : FreeGroup (Fin m)}
    {D : LinkData (Fin m)} {S : Satellite J w T.U D}
    {A F : Set (E 4)}

theorem coordinate_homeo (h : Diffeomorphic (pad 4 '' A) Z.pts) :
    Nonempty (A ≃ₜ Z.pts) := by
  obtain ⟨_,hd⟩ := h
  obtain ⟨e⟩ := hd.top.homeomorphic
  exact ⟨((pad_embedding (by decide : 4 ≤ 10)).homeomorphImage A).trans e⟩

theorem replacement_homeo (h : T.Replacement S Z) : Nonempty (T.A.pts ≃ₜ Z.pts) := by
  obtain ⟨g,k,e⟩ := h.replacement
  obtain ⟨_,a,_⟩ := T.rounding.round
  obtain ⟨_,b,_⟩ := h.rounding.round
  obtain ⟨_,i,_⟩ := a.inverse_exists
  exact (b.comp (((h.position.matches_upper k).restrict sdiff_subset e).comp i)).homeomorphic

/-- The same replacement gives the collar isotopy and the comparison
of the chosen rounded exteriors. -/
theorem matched (h : T.Replacement S Z) (e : L.coordinates = c.cut D)
    (a : Diffeomorphic (pad 4 '' A) T.A.pts) (b : Diffeomorphic (pad 4 '' F) Z.pts) :
    L.InCollar U ∧ Nonempty (F ≃ₜ A) := by
  obtain ⟨_,k,_⟩ := h.replacement
  obtain ⟨i⟩ := coordinate_homeo a
  obtain ⟨j⟩ := coordinate_homeo b
  obtain ⟨p⟩ := replacement_homeo h
  exact ⟨in_collar e h.position k,⟨(j.trans p.symm).trans i.symm⟩⟩

end Brunnian.StandardDisk
