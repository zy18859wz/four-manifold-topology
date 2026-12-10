import SeifertKnotChoice
import Mathlib.LinearAlgebra.Isomorphisms

/-! Column-presentation invariance under the two elementary Seifert-matrix
enlargements. The distinguished new hyperbolic pair is indexed first. -/
noncomputable section
open Function Matrix Submodule
namespace EmbeddedSurfaces.Geometry.KnotChoice
local notation "Λ" => LaurentPolynomial ℤ
namespace Seifert
variable {R : Type*} [CommRing R] {n : ℕ}

private def join (a b : R) (w : Fin n→R) : Fin (n+2) →R :=
  Fin.cons a (Fin.cons b w)
private def tail (v : Fin (n+2)→R) (i : Fin n) := v i.succ.succ

private def reduce (b : Fin n→R) (v : Rˣ) : (Fin (n+2)→R) →ₗ[R] (Fin n→R) where
  toFun x i := tail x i - b i * (↑v⁻¹ * x 1)
  map_add' x y := by ext i; simp [tail]; ring
  map_smul' a x := by ext i; simp [tail]; ring

/-- Eliminate two generators when their two off-diagonal coefficients are
units and the last generator has no interactions with the old block. -/
private def eliminate (P : Matrix (Fin n) (Fin n) R) (E : Matrix (Fin (n+2)) (Fin (n+2)) R)
    (b : Fin n→R) (u v : Rˣ)
    (top : ∀ a s w,(E *ᵥ join a s w) 0=(E *ᵥ join a 0 w) 0+↑u*s)
    (mid : ∀ x,(E *ᵥ x) 1=↑v*x 0)
    (rest : ∀ x i,(E *ᵥ x) i.succ.succ=(P *ᵥ tail x) i+b i*x 0) :
    ((Fin (n+2)→R) ⧸ E.mulVecLin.range) ≃ₗ[R] (Fin n→R) ⧸ P.mulVecLin.range := by
  let f := P.mulVecLin.range.mkQ.comp (reduce b v)
  have onto : Surjective f := by
    intro z
    obtain ⟨w,rfl⟩ := P.mulVecLin.range.mkQ_surjective z
    refine ⟨join 0 0 w,?_⟩
    apply congrArg P.mulVecLin.range.mkQ
    ext i
    simp [reduce,join,tail]
  have ker : f.ker=E.mulVecLin.range := by
    ext x
    change f x=0 ↔ ∃ w,E *ᵥ w=x
    change Submodule.Quotient.mk ((reduce b v) x)=0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨w,hw⟩
      let a := (↑v⁻¹:R) * x 1
      let t := (↑u⁻¹:R) * (x 0 - (E *ᵥ join a 0 w) 0)
      refine ⟨join a t w,?_⟩
      ext i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) i
      · rw [top]
        simp [t,←mul_assoc]
      · change (E *ᵥ join a t w) 1=x 1
        rw [mid]
        simp [join,a,←mul_assoc]
      · rw [rest]
        have e := congrFun hw j
        change (P *ᵥ w) j=tail x j-b j*a at e
        change (P *ᵥ w) j+b j*a=tail x j
        rw [e,sub_add_cancel]
    · rintro ⟨w,rfl⟩
      refine ⟨tail w,?_⟩
      ext i
      change (P *ᵥ tail w) i=(E *ᵥ w) i.succ.succ-b i*(↑v⁻¹*((E *ᵥ w) 1))
      rw [rest,mid]
      simp [←mul_assoc]
  exact (Submodule.quotEquivOfEq _ _ ker.symm).trans (LinearMap.quotKerEquivOfSurjective f onto)


/-- Integral elementary enlargement; the Boolean chooses which off-diagonal
entry of the new pair is 1. The old-old block is precisely V. -/
def enlarge (V : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n→ℤ) (d : ℤ) (side : Bool) :
    Matrix (Fin (n+2)) (Fin (n+2)) ℤ :=
  Fin.cons (join d (if side then 1 else 0) a)
    (Fin.cons (join (if side then 0 else 1) 0 (fun _ => 0)) (fun i => join (b i) 0 (V i)))

private def tUnit : Λˣ := (LaurentPolynomial.isUnit_T (R:=ℤ) 1).unit
private theorem tUnit_val : (tUnit:Λ)=LaurentPolynomial.T 1 := IsUnit.unit_spec _
private def unitA : Bool → Λˣ | true => tUnit | false => -1

/-- Both elementary enlargements preserve the complete integral Laurent
module defined by the column relations of tV − Vᵀ. -/
def enlargementEquiv (V : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n→ℤ) (d : ℤ) (side : Bool) :
    Presented (enlarge V a b d side) ≃ₗ[Λ] Presented V := by
  let E := enlarge V a b d side
  let col := fun i => (LaurentPolynomial.T 1 : Λ)*(b i:Λ) - (a i:Λ)
  apply eliminate (matrix V) (matrix E) col (unitA side) (unitA (!side))
  · intro x y w
    cases side <;> simp [E,matrix,enlarge,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,join,unitA,tUnit_val] <;> ring
  · intro x
    change (matrix E *ᵥ x) (Fin.succ 0)=_
    cases side <;> simp [E,matrix,enlarge,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,join,unitA,tUnit_val]
  · intro x i
    cases side <;> simp [E,matrix,enlarge,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,join,tail,col,add_comm]
end Seifert
end EmbeddedSurfaces.Geometry.KnotChoice
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Seifert.enlargementEquiv
