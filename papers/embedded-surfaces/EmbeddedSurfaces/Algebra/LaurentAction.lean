import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift

/-! A specified additive automorphism acts as the positive Laurent variable. -/

noncomputable section

namespace EmbeddedSurfaces.LaurentAction

variable {A : Type*} [AddCommGroup A]

local instance {C : Type*} [AddCommGroup C] : Group (C ≃+ C) :=
  inferInstanceAs (Group (Multiplicative (AddAut C)))

private def powers (T : A ≃+ A) : Multiplicative ℤ →* AddMonoid.End A where
  toFun n := ((zpowersHom _ T) n).toAddMonoidHom
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl

/-- Evaluate at a specified automorphism in the endomorphism ring. -/
def eval (T : A ≃+ A) : LaurentPolynomial ℤ →+* AddMonoid.End A :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom _) (powers T) (fun n _ => Int.cast_commute n _)

/-- Restrict scalars along evaluation at the automorphism. -/
abbrev moduleOf (T : A ≃+ A) : Module (LaurentPolynomial ℤ) A :=
  Module.compHom A (eval T)

theorem variable_apply (T : A ≃+ A) (a : A) :
    eval T (LaurentPolynomial.T 1) a = T a := by
  change eval T (AddMonoidAlgebra.single 1 1) a = _
  rw [eval, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  change (T ^ (1 : ℤ)) a = T a
  rw [zpow_one]


/-- An additive isomorphism commuting with the positive variable is linear
for the corresponding Laurent actions on both groups. -/
def linearEquivOfIntertwines {B : Type*} [AddCommGroup B]
    (T : A ≃+ A) (U : B ≃+ B) (e : A ≃+ B) (he : ∀ a, e (T a) = U (e a)) :
    letI := moduleOf T
    letI := moduleOf U
    A ≃ₗ[LaurentPolynomial ℤ] B := by
  letI := moduleOf T
  letI := moduleOf U
  let c : (A ≃+ A) →* (B ≃+ B) :=
    { toFun := fun v => (e.symm.trans v).trans e
      map_one' := by ext b; exact e.apply_symm_apply b
      map_mul' := by
        intro v w; ext b
        change e (v (w (e.symm b))) = e (v (e.symm (e (w (e.symm b)))))
        rw [e.symm_apply_apply] }
  have hT : c T = U := by ext b; simpa [c] using he (e.symm b)
  have hp (n : ℤ) (a : A) : e ((T ^ n) a) = (U ^ n) (e a) := by
    have h := congrArg (fun v : B ≃+ B => v (e a)) (map_zpow c T n)
    rw [hT] at h
    simpa [c] using h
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
