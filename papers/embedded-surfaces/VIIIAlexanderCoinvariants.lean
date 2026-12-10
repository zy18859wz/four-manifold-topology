import MarkedAbelianization
import MeridionalComparison
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The commutator subgroup of a cyclically abelianized group has trivial
Alexander coinvariants. We use the splitting determined by its positive meridian. -/
noncomputable section
open Function
namespace EmbeddedSurfaces.Alexander

private def fixesQuotient {G C : Type*} [Group G] [CommGroup C]
    (m : Marking G) (f : m.character.ker →* C) : Subgroup G where
  carrier := {g | ∀ y, f (MulAut.conjNormal g y) = f y}
  one_mem' y := by simp
  mul_mem' {a b} ha hb y := by rw [map_mul]; exact (ha _).trans (hb y)
  inv_mem' {a} ha y := by
    have h := ha (MulAut.conjNormal a⁻¹ y)
    rw [map_inv] at h
    simpa using h.symm

/-- Any meridian-invariant abelian quotient of the character kernel is trivial
when that kernel lies in the derived group. -/
theorem kernel_invariant_trivial {G C : Type*} [Group G] [CommGroup C]
    (m : Marking G) (derived : m.character.ker ≤ commutator G)
    (f : m.character.ker →* C)
    (fix : ∀ y, f (MulAut.conjNormal m.meridian y) = f y) (y : m.character.ker) :
    f y = 1 := by
  let s := (powers m).comp m.character
  let k (g : G) : m.character.ker :=
    ⟨g * (s g)⁻¹, by simp only [MonoidHom.mem_ker, map_mul, map_inv, s, MonoidHom.comp_apply, character_powers, mul_inv_cancel]⟩
  have split (g h : G) : k (g*h) = k g * MulAut.conjNormal (s g) (k h) := by
    apply Subtype.ext
    change (g*h)*(s (g*h))⁻¹ = (g*(s g)⁻¹)*(s g*(h*(s h)⁻¹)*(s g)⁻¹)
    rw [map_mul, mul_inv_rev]
    group
  have sp (g : G) : s g ∈ fixesQuotient m f :=
    (fixesQuotient m f).zpow_mem fix (m.character g).toAdd
  let F : G →* C := {
    toFun g := f (k g)
    map_one' := by
      have h : k 1 = 1 := Subtype.ext (by simp [k])
      rw [h, map_one]
    map_mul' g h := by
      rw [split, map_mul, sp g (k h)] }
  have hy : k y.val = y := by
    apply Subtype.ext
    simp [k, s, MonoidHom.mem_ker.mp y.property]
  have hF := Group.Abelianization.commutator_le_ker F (derived y.property)
  change f (k y.val) = 1 at hF
  rwa [hy] at hF

/-- Multiplication by the actual positive deck variable minus one is surjective. -/
theorem variable_sub_one_surjective {G : Type*} [Group G] (m : Marking G)
    (derived : m.character.ker ≤ commutator G) :
    Surjective (fun x : Carrier m => ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ)-1) • x) := by
  let δ : Carrier m →ₗ[LaurentPolynomial ℤ] Carrier m :=
    ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ)-1) • LinearMap.id
  let q := δ.range.mkQ
  let f : m.character.ker →* Multiplicative (Carrier m ⧸ δ.range) := {
    toFun x := .ofAdd (q (ofKernel m x))
    map_one' := by simp
    map_mul' x y := by simp }
  have hf (y : m.character.ker) : f (MulAut.conjNormal m.meridian y) = f y := by
    apply congrArg Multiplicative.ofAdd
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (Submodule.Quotient.mk_eq_zero δ.range).mpr
    refine ⟨ofKernel m y, ?_⟩
    change ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) - 1) • (ofKernel m y) = _
    rw [sub_smul, one_smul, variable_smul]
    rfl
  intro x
  obtain ⟨y, rfl⟩ := ofKernel_surjective m x
  have h := kernel_invariant_trivial m derived f hf y
  change Submodule.Quotient.mk (p := δ.range) (ofKernel m y) = 0 at h
  exact (Submodule.Quotient.mk_eq_zero δ.range).mp h

/-- Isomorphisms of Laurent modules carry the coinvariant calculation. -/
theorem variable_sub_one_transfer {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module (LaurentPolynomial ℤ) A] [Module (LaurentPolynomial ℤ) B]
    (e : A ≃ₗ[LaurentPolynomial ℤ] B)
    (h : Surjective (fun x : A => ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ)-1) • x)) :
    Surjective (fun x : B => ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ)-1) • x) := by
  intro y
  obtain ⟨x, hx⟩ := h (e.symm y)
  refine ⟨e x, ?_⟩
  exact (e.map_smul _ x).symm.trans ((congrArg e hx).trans (e.apply_symm_apply y))

end EmbeddedSurfaces.Alexander

namespace EmbeddedSurfaces.Geometry.MeridianCover
variable {k : ℕ} {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
  {f : Y → X} {oY : Orientation k Y} {oX : Orientation (k+2) X}

/-- The positive deck action on integral homology of a meridional cover
has zero coinvariant quotient. -/
theorem variable_sub_one_surjective (P : MeridianCover f oY oX) :
    Surjective (fun x : P.AlexanderModule => ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ)-1) • x) := by
  have hk : P.traversalMarking.character.ker = commutator P.TraversalGroup :=
    P.coordinateCharacter_ker (MulEquiv.refl _)
  exact Alexander.variable_sub_one_transfer P.alexanderComparison.symm
    (Alexander.variable_sub_one_surjective P.traversalMarking hk.le)

end EmbeddedSurfaces.Geometry.MeridianCover

#print axioms EmbeddedSurfaces.Alexander.kernel_invariant_trivial
#print axioms EmbeddedSurfaces.Alexander.variable_sub_one_surjective
#print axioms EmbeddedSurfaces.Alexander.variable_sub_one_transfer
#print axioms EmbeddedSurfaces.Geometry.MeridianCover.variable_sub_one_surjective
