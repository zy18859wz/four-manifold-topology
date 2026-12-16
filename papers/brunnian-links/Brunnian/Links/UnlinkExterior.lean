module

public import Brunnian.Basis.DrilledPosition
public import Brunnian.Links.Recognition
public import Brunnian.Links.Boundary

/-! # The compact exterior, the boundary and the reverse surgery of the unlink -/

@[expose] public section
noncomputable section
namespace Brunnian.LinkData
open Set
variable {ι : Type} [Finite ι] (D : LinkData ι)

theorem solid_sum_of_surgery (P : BasisInputs) (s : HandleFacts) (l : LinkShapes)
    (h : IsJ (Nat.card ι) D.Y) (hb : D.HasBasis) : SolidSum (Nat.card ι) D.X.pts := by
  obtain ⟨R⟩ := P.gluing.round
  have e : WithHandles (Nat.card ι) R.S.pts D.Y.pts := by rw [R.pts]; exact h.2
  obtain ⟨b,r⟩ := D.cores_of_basis P.surgery s l hb
  have pos := Basis.product_position P.position R.closed R.sc h.1 e D.surgery.old b r
  have z := Basis.solid_sum P.gluing.puncture P.gluing.attach R.pts h.1 D.surgery.old pos
  exact z.post ⟨_,D.outside⟩

/-- The complete unmarked description for any choices of normal coordinates
and ordinary surgery on an unlink. The boundary bijection is marked by the
actual images of S¹ × S². -/
theorem unlink_exterior (P : RecognitionInputs) (h : Spanned D.L (sphere 4)) :
    SolidSum (Nat.card ι) D.X.pts ∧
    (∃ f : ι ≃ ComponentsOf (bd4 D.X.pts), ∀ i, (f i).val = D.u i '' seam) ∧
    D.HasBasis ∧ IsJ (Nat.card ι) D.Y := by
  obtain ⟨hy,hb⟩ := D.standard P h
  exact ⟨D.solid_sum_of_surgery P.basis P.std P.shapes hy hb,D.boundary_components,hb,hy⟩

end Brunnian.LinkData
