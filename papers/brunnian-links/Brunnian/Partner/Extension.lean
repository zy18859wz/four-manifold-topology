module

public import Brunnian.Geometry.Models

/-! # The boundary extension input for a single handle -/

@[expose] public section

namespace Brunnian

/-- Every smooth boundary diffeomorphism of S¹ × D³ extends over the
handle. Laudenbach–Poénaru, proof of Theorem A, pp. 341–342. No
orientation or product condition is imposed on the boundary map. -/
def HandleExtension : Prop :=
  ∀ δ : V → V, IsDiff δ seam seam → ∃ g, IsDiff g handle handle ∧ Set.EqOn g δ seam

end Brunnian

