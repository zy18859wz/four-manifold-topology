import VIIIKnotClosure
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Coordinate frame for a nonzero tangent in three-space and a fixed vector
outside its span. On the standard axis the induced complex normal coordinate
is exactly the identity. -/
noncomputable section
open Set Function Matrix
open scoped Matrix
namespace EmbeddedSurfaces.Geometry.KnotChoice.LongFrame
open Rim
private def vec : Slice →ₗ[ℝ] (Fin 3→ℝ) where
  toFun x:=![x.1,x.2.re,x.2.im]
  map_add' x y:=by ext i; fin_cases i <;> rfl
  map_smul' c x:=by ext i; fin_cases i <;> simp
private theorem vec_inj : Injective vec := by
  intro x y h
  exact Prod.ext (congrFun h 0) (Complex.ext (congrFun h 1) (congrFun h 2))

def cross (u v : Slice) : Slice :=
  (u.2.re*v.2.im-u.2.im*v.2.re,Complex.mk (u.2.im*v.1-u.1*v.2.im) (u.1*v.2.re-u.2.re*v.1))
private theorem vec_cross (u v : Slice) : vec (cross u v)=crossProduct (vec u) (vec v) := by
  ext i; fin_cases i <;> rfl

theorem independent {T v : Slice} (nonzero : T≠0) (away : ∀ c : ℝ,c • T≠v)
    {b c d : ℝ} (eqn : b • T + c • v + d • cross T v = 0) : b=0 ∧ c=0 ∧ d=0 := by
  have hT : vec T≠0:=fun h=>nonzero (vec_inj (h.trans vec.map_zero.symm))
  have linear : LinearIndependent ℝ ![vec T,vec v]:= (LinearIndependent.pair_iff' hT).mpr
    (fun z same=>away z (vec_inj ((vec.map_smul z T).trans same)))
  have nc:=crossProduct_ne_zero_iff_linearIndependent.mpr linear
  have e:=congrArg vec eqn
  simp only [map_add,map_smul,map_zero,vec_cross] at e
  have orth:=congrArg (fun p : Fin 3→ℝ=> p ⬝ᵥ crossProduct (vec T) (vec v)) e
  simp only [add_dotProduct,smul_dotProduct,dot_self_cross,dot_cross_self,mul_zero,zero_add,zero_dotProduct,smul_eq_mul] at orth
  obtain rfl : d=0:=(mul_eq_zero.mp orth).resolve_right (fun h=>nc (dotProduct_self_eq_zero.mp h))
  rw [zero_smul,add_zero] at e
  exact ⟨(LinearIndependent.pair_iff.mp linear _ _ e).1,(LinearIndependent.pair_iff.mp linear _ _ e).2,rfl⟩

def normal (T v : Slice) : ℂ →ₗ[ℝ] Slice where
  toFun z:=(z/v.2).re • (v-v.1 • T) + (z/v.2).im • cross T v
  map_add' x y:=by simp only [add_div,Complex.add_re,Complex.add_im,add_smul]; abel
  map_smul' t x:=by
    simp only [smul_div_assoc,Complex.smul_re,Complex.smul_im,smul_eq_mul,mul_smul,smul_add]
    rfl

theorem transverse {T v : Slice} (nonzero : T≠0) (away : ∀ c : ℝ,c•T≠v)
    (endCoord : v.2≠0) {k : ℝ} {z : ℂ} (eqn : k • T + normal T v z=0) : k=0 ∧ z=0 := by
  let w:=z/v.2
  have h : (k-w.re*v.1) • T + w.re • v + w.im • cross T v=0:=by
    rw [←eqn]; change _=k • T+(w.re • (v-v.1 • T)+w.im • cross T v)
    rw [sub_smul,mul_smul,smul_sub]; abel
  obtain ⟨A,B,C⟩:=independent nonzero away h
  have hz : w=0:=Complex.ext B C
  exact ⟨by simpa [B] using A,(div_eq_zero_iff.mp hz).resolve_right endCoord⟩

theorem normal_end (v : Slice) (h : v.2≠0) (z : ℂ) : normal (1,0) v z=(0,z) := by
  let w:=z/v.2
  have e : w*v.2=z := div_mul_cancel₀ z h
  apply Prod.ext
  · simp [normal,cross]
  · apply Complex.ext
    · simpa [normal,cross,Complex.mul_re,w,sub_eq_add_neg] using congrArg Complex.re e
    · simpa [normal,cross,Complex.mul_im,w] using congrArg Complex.im e
end EmbeddedSurfaces.Geometry.KnotChoice.LongFrame
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.LongFrame.independent
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.LongFrame.transverse
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.LongFrame.normal_end
