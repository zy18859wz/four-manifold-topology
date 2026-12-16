module

public import Brunnian.Relative.Family

/-!
# Independence of auxiliary choices in a compact disk exterior
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative
open Set Function

variable {ι : Type} [Finite ι] {L : ι → Region} {A : Four}

/-- Applies to any admissible system of tubes and to any smooth rounding. -/
theorem DiskExterior.interior (h : DiskExterior L A) (col : DiskCollars) :
    Diffeomorphic (int4 A.pts) (openDisks L) := by
  obtain ⟨sub,g,u,hg,hu,_,_,f,_,hf,_⟩ := h
  have cmp : IsDiff g (openDisks L) (int4 plus \ ⋃ i, displayed g L i) := by
    have hi := hg.on_inside 4
    apply hi.toIsEmb.on_image sdiff_subset
    unfold displayed
    rw [hi.inj.image_sdiff,hg.inj.image_inter inside_subset (iUnion_subset sub),
      hi.image,image_iUnion]
    ext x
    simp only [mem_sdiff,mem_inter_iff]
    tauto
  exact Diffeomorphic.trans (Diffeomorphic.symm ⟨_,hf⟩)
    ((col hu).1.trans (Diffeomorphic.symm ⟨_,cmp⟩))

variable {m : ℕ} {D D' : Fin m → Region} {Z Z' A' : Four}

/-- Compact and interior distinctions are independent of all auxiliary choices. -/
theorem DifferentDisks.any_disk_exteriors (h : DifferentDisks D D' Z Z') (col : DiskCollars)
    (a : DiskExterior D A) (b : DiskExterior D' A') :
    (¬ Diffeomorphic A.pts A'.pts) ∧ ¬ Diffeomorphic (int4 A.pts) (int4 A'.pts) :=
  h.any_exteriors (a.interior col) (b.interior col)

end Brunnian.Relative
