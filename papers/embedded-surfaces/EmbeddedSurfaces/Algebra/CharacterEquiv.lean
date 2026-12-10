import EmbeddedSurfaces.Algebra.AlexanderMap

/-! Changing the positive lift of a character preserves its full Laurent module. -/
noncomputable section
namespace EmbeddedSurfaces.Alexander
variable {G H : Type*} [Group G] [Group H]

/-- A character-preserving isomorphism suffices. Different lifts of +1
induce the same automorphism on the abelianization of the kernel. -/
def equivOfCharacterIso (a : Marking G) (b : Marking H) (e : G ≃* H)
    (hc : ∀ g, b.character (e g) = a.character g) :
    Carrier a ≃ₗ[LaurentPolynomial ℤ] Carrier b := by
  let c : Marking H := ⟨b.character, e a.meridian, (hc _).trans a.positive⟩
  let first := equivOfMarkedIso a c e hc rfl
  let second : Carrier c ≃ₗ[LaurentPolynomial ℤ] Carrier b := by
    apply LaurentAction.linearEquivOfIntertwines (conjugation c c.meridian)
      (conjugation b b.meridian) (AddEquiv.refl _)
    intro x
    exact DFunLike.congr_fun (conjugation_eq b (c.positive.trans b.positive.symm)) x
  exact first.trans second

end EmbeddedSurfaces.Alexander
