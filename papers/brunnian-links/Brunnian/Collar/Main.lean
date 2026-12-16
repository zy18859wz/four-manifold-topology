module

public import Brunnian.Collar.Product
public import Brunnian.Collar.Interior
public import Brunnian.Background.Products

/-!
# Consequences of the ordinary smooth collar theorem

The product collar and interior inclusion are derived from the same
smooth collar. The marked version also uses an isotopy of one positive
affine disk in the 3-ball.
-/

@[expose] public section
namespace Brunnian

theorem standard_interior_collar (s : SmoothCollars) : InteriorCollar := by
  intro X
  obtain ⟨d⟩ := s X
  exact d.interior

end Brunnian
