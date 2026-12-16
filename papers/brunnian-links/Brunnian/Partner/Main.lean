module

public import Brunnian.Partner.Exhaustion

/-! # The essential embedding criterion, (ii) → (iii) -/

@[expose] public section
noncomputable section
namespace Brunnian

/-- Theorem 2.1, implication (ii) → (iii). No input about any particular
two-knot occurs in this implication. -/
theorem standardInterior_of_intoHandle (P : RegroupingInputs) {A : Four}
    (compact : A.Compact) (bd : BoundaryIso A) (h : IntoHandle A) :
    Diffeomorphic (int4 A.pts) cylinder := by
  obtain ⟨H, model, cof⟩ := cofinal_handles P compact bd h
  exact Partner.standard_of_cofinal P.partner.standard P.partner.openInteriors
    P.partner.tubes P.glue compact model cof

end Brunnian

