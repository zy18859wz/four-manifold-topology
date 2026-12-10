import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.GroupAction.ConjAct
import EmbeddedSurfaces.Algebra.LaurentAction
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.MonoidAlgebra.Lift

/-! Group-side Alexander module, with the sign convention of Niu, §15.1. -/

noncomputable section

namespace EmbeddedSurfaces.Alexander

variable {G : Type*} [Group G]

/-- An integral character together with a distinguished element mapping to positive one. -/
structure Marking (G : Type*) [Group G] where
  character : G →* Multiplicative ℤ
  meridian : G
  positive : character meridian = Multiplicative.ofAdd 1

/-- The abelianization of the kernel, written additively. -/
def Carrier (m : Marking G) := Additive (Group.Abelianization m.character.ker)

instance (m : Marking G) : AddCommGroup (Carrier m) :=
  inferInstanceAs (AddCommGroup (Additive (Group.Abelianization m.character.ker)))

/-- Conjugation by an exterior element on the abelianized kernel. -/
def conjugation (m : Marking G) (g : G) : Carrier m ≃+ Carrier m :=
  MulEquiv.toAdditive (MulAut.conjNormal (H := m.character.ker) g).abelianizationCongr

/-- Representatives in the same character fiber induce exactly the same automorphism. -/
theorem conjugation_eq (m : Marking G) {g h : G} (e : m.character g = m.character h) :
    conjugation m g = conjugation m h := by
  let k : m.character.ker := ⟨g * h⁻¹, by simp [MonoidHom.mem_ker, e]⟩
  apply AddEquiv.ext
  intro a
  obtain ⟨x, rfl⟩ := Group.Abelianization.surjective_of (G := m.character.ker) (Additive.toMul a)
  change Group.Abelianization.of (MulAut.conjNormal g x) = Group.Abelianization.of (MulAut.conjNormal h x)
  have eqn : MulAut.conjNormal g x = k * MulAut.conjNormal h x * k⁻¹ := by
    apply Subtype.ext
    change g * _ * g⁻¹ = (g * h⁻¹) * (h * _ * h⁻¹) * (g * h⁻¹)⁻¹
    simp [mul_assoc]
  simp [eqn, mul_comm, mul_left_comm]

instance (m : Marking G) : Module (LaurentPolynomial ℤ) (Carrier m) :=
  LaurentAction.moduleOf (conjugation m m.meridian)

/-- Multiplication by the variable is conjugation by the positive meridian. -/
theorem variable_smul (m : Marking G) (a : Carrier m) :
    (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • a = conjugation m m.meridian a := by
  exact LaurentAction.variable_apply _ _

end EmbeddedSurfaces.Alexander
