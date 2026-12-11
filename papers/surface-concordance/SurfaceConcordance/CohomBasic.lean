import Mathlib.RepresentationTheory.Basic

/-! Degree one with local coefficients. A normalized value at a vertex
identifies a cocycle with its values on loops. A change at the vertex
contributes the principal crossed homomorphism g ↦ ρ(g)m - m. -/
namespace SurfaceConcordance

def H1Vanishing {G M : Type*} [Group G] [AddCommGroup M]
    (ρ : Representation ℤ G M) : Prop :=
  ∀ c : G → M, (∀ g h, c (g * h) = c g + ρ g (c h)) →
    ∃ m, ∀ g, c g = ρ g m - m

end SurfaceConcordance
