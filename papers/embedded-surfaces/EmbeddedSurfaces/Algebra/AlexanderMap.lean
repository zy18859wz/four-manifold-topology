import EmbeddedSurfaces.Algebra.Alexander

/-! Functoriality of the Alexander module under homomorphisms of marked groups. -/
noncomputable section

namespace EmbeddedSurfaces.LaurentAction

local instance {C : Type*} [AddCommGroup C] : Group (C ≃+ C) :=
  inferInstanceAs (Group (Multiplicative (AddAut C)))

/-- Every additive homomorphism intertwining the positive variables is Laurent-linear. -/
def linearMapOfIntertwines {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (T : A ≃+ A) (U : B ≃+ B) (e : A →+ B) (he : ∀ a, e (T a) = U (e a)) :
    letI := moduleOf T
    letI := moduleOf U
    A →ₗ[LaurentPolynomial ℤ] B := by
  letI := moduleOf T
  letI := moduleOf U
  have hi (x : A) : e (T.symm x) = U.symm (e x) := by
    apply U.injective
    rw [← he, T.apply_symm_apply, U.apply_symm_apply]
  have hp (n : ℤ) : ∀ a, e ((T ^ n) a) = (U ^ n) (e a) := by
    induction n with
    | zero => intro a; rw [zpow_zero, zpow_zero]; rfl
    | succ n ih =>
      intro a
      rw [zpow_add_one, zpow_add_one]
      exact (ih (T a)).trans (congrArg (U ^ n) (he a))
    | pred n ih =>
      intro a
      rw [zpow_sub_one, zpow_sub_one]
      exact (ih (T.symm a)).trans (congrArg (U ^ (-(n : ℤ))) (hi a))
  refine { e with map_smul' := ?_ }
  intro f a
  change e (eval T f a) = eval U f (e a)
  induction f using LaurentPolynomial.induction_on' with
  | add p q ih jh =>
    rw [map_add, map_add]
    change e (eval T p a + eval T q a) = eval U p (e a) + eval U q (e a)
    rw [map_add, ih, jh]
  | C_mul_T n k =>
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    rw [eval, eval, AddMonoidAlgebra.liftNCRingHom_single, AddMonoidAlgebra.liftNCRingHom_single]
    change e ((k : AddMonoid.End A) ((T ^ n) a)) = (k : AddMonoid.End B) ((U ^ n) (e a))
    simp only [AddMonoid.End.intCast_apply, map_zsmul, hp]

end EmbeddedSurfaces.LaurentAction

namespace EmbeddedSurfaces.Alexander

variable {G H : Type*} [Group G] [Group H]

/-- Restrict a character-preserving homomorphism to the kernels. -/
def kernelMap (a : Marking G) (b : Marking H) (f : G →* H)
    (hc : ∀ x, b.character (f x) = a.character x) : a.character.ker →* b.character.ker where
  toFun x := ⟨f x.val, (hc x.val).trans x.property⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' x y := Subtype.ext (map_mul f x.val y.val)

/-- The Alexander class of a character-zero group element. -/
def ofKernel (a : Marking G) (x : a.character.ker) : Carrier a :=
  Additive.ofMul (Group.Abelianization.of x)

theorem ofKernel_surjective (a : Marking G) : Function.Surjective (ofKernel a) :=
  fun x => Group.Abelianization.surjective_of (G := a.character.ker) (Additive.toMul x)

@[simp] theorem ofKernel_one (a : Marking G) : ofKernel a 1 = 0 :=
  congrArg Additive.ofMul (map_one (Group.Abelianization.of (G := a.character.ker)))

@[simp] theorem ofKernel_mul (a : Marking G) (x y : a.character.ker) :
    ofKernel a (x * y) = ofKernel a x + ofKernel a y := rfl

/-- The module homomorphism induced by a homomorphism preserving characters
and their specified meridians. -/
def linearMap (a : Marking G) (b : Marking H) (f : G →* H)
    (hc : ∀ x, b.character (f x) = a.character x) (hm : f a.meridian = b.meridian) :
    Carrier a →ₗ[LaurentPolynomial ℤ] Carrier b := by
  let u : Carrier a →+ Carrier b := (Group.Abelianization.map (kernelMap a b f hc)).toAdditive
  apply LaurentAction.linearMapOfIntertwines _ _ u
  intro x
  obtain ⟨y, rfl⟩ := ofKernel_surjective a x
  change Group.Abelianization.of (kernelMap a b f hc (MulAut.conjNormal a.meridian y)) =
    Group.Abelianization.of (MulAut.conjNormal b.meridian (kernelMap a b f hc y))
  apply congrArg Group.Abelianization.of
  apply Subtype.ext
  change f (a.meridian * y.val * a.meridian⁻¹) = b.meridian * f y.val * b.meridian⁻¹
  simp [hm]

@[simp] theorem linearMap_ofKernel (a : Marking G) (b : Marking H) (f : G →* H)
    (hc : ∀ x, b.character (f x) = a.character x) (hm : f a.meridian = b.meridian)
    (x : a.character.ker) :
    linearMap a b f hc hm (ofKernel a x) = ofKernel b (kernelMap a b f hc x) := rfl

/-- A group isomorphism preserving the integral character and the positive
meridian gives an isomorphism of Alexander modules. -/
def equivOfMarkedIso (a : Marking G) (b : Marking H) (e : G ≃* H)
    (hc : ∀ x, b.character (e x) = a.character x) (hm : e a.meridian = b.meridian) :
    Carrier a ≃ₗ[LaurentPolynomial ℤ] Carrier b := by
  let f := linearMap a b e.toMonoidHom hc hm
  have ic (y : H) : a.character (e.symm y) = b.character y := by
    simpa only [e.apply_symm_apply] using (hc (e.symm y)).symm
  let g := linearMap b a e.symm.toMonoidHom ic (e.symm_apply_eq.mpr hm.symm)
  refine LinearEquiv.ofLinearMap f g ?_ ?_
  · ext x
    obtain ⟨y, rfl⟩ := ofKernel_surjective b x
    exact congrArg (ofKernel b) (Subtype.ext (e.apply_symm_apply y.val))
  · ext x
    obtain ⟨y, rfl⟩ := ofKernel_surjective a x
    exact congrArg (ofKernel a) (Subtype.ext (e.symm_apply_apply y.val))

end EmbeddedSurfaces.Alexander
