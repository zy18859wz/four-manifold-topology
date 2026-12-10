import IXHyperMobius
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! The projective Poincaré action constructed by congruence on the Hermitian model. -/
noncomputable section
open Set Function Topology Matrix
open scoped MatrixGroups ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius
open private denominator_pos ext_height from IXHyperMobius
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private def forms (z : ℂ) (h : ℂ) : Mat := !![(z*conj z+h^2)/h,z/h;conj z/h,1/h]
def form (p : Upper) : Mat := forms (horizontal p) (p.val 2)
private theorem f00 (p : Upper) : form p 0 0=(horizontal p*conj (horizontal p)+(p.val 2:ℂ)^2)/(p.val 2:ℂ) := rfl
private theorem f01 (p : Upper) : form p 0 1=horizontal p/(p.val 2:ℂ) := rfl
private theorem f10 (p : Upper) : form p 1 0=conj (horizontal p)/(p.val 2:ℂ) := rfl
private theorem f11 (p : Upper) : form p 1 1=1/(p.val 2:ℂ) := rfl
private theorem sc (z : ℂ) : star z=conj z := rfl
private theorem hne (p : Upper) : (p.val 2 : ℂ)≠0 := by exact_mod_cast p.property.ne'
private theorem form_det (p : Upper) : (form p).det=1 := by
  rw [det_fin_two,f00,f01,f10,f11]
  field_simp [hne p]
  ring

private theorem hermitian (p : Upper) : (form p).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j
  · change conj (form p 0 0)=form p 0 0
    rw [f00]; simp [mul_comm]
  · change conj (form p 1 0)=form p 0 1
    rw [f10,f01]; simp
  · change conj (form p 0 1)=form p 1 0
    rw [f10,f01]; simp
  · change conj (form p 1 1)=form p 1 1
    rw [f11]; simp

private def fromPair (z : ℂ) (h : ℝ) (pos : 0<h) : Upper := ⟨![z.re,z.im,h],pos⟩
private theorem xy_fromPair (z : ℂ) (h : ℝ) (pos : 0<h) : horizontal (fromPair z h pos)=z := rfl

/-- The Poincaré extension on the upper half-space, prior to projectivization. -/
def applyMatrix (a : SL) (p : Upper) : Upper :=
  fromPair (numerator a p / (denominator a p : ℂ)) (p.val 2/denominator a p) (div_pos p.property (denominator_pos a p))

@[simp] theorem apply_xy (a : SL) (p : Upper) : horizontal (applyMatrix a p)=numerator a p / (denominator a p : ℂ) := rfl
@[simp] theorem apply_height (a : SL) (p : Upper) : (applyMatrix a p).val 2=p.val 2/denominator a p := rfl

private theorem form_eq {B C : Mat} (hB : B.IsHermitian) (hC : C.IsHermitian)
    (d : B.det=C.det) (t : B 1 1 = C 1 1) (nt : C 1 1 ≠ 0) (s : B 0 1=C 0 1) : B=C := by
  have c : B 1 0=C 1 0 := by rw [←hB.apply 1 0,←hC.apply 1 0,s]
  have a : B 0 0=C 0 0 := by
    rw [det_fin_two,det_fin_two,t,s,c] at d
    exact mul_right_cancel₀ nt (sub_left_inj.mp d)
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem form_injective : Injective form := by
  intro p q eqn
  have t:=congrArg (fun A : Mat=>A 1 1) eqn
  change 1/(p.val 2:ℂ)=1/(q.val 2:ℂ) at t
  have e : p.val 2=q.val 2 := by exact_mod_cast inv_injective (by simpa using t : (p.val 2:ℂ)⁻¹=(q.val 2:ℂ)⁻¹)
  apply ext_height _ e
  have s:=congrArg (fun A : Mat=>A 0 1) eqn
  change horizontal p/(p.val 2:ℂ)=horizontal q/(q.val 2:ℂ) at s
  rw [e] at s
  exact (div_left_inj₀ (hne q)).mp s

/-- Applying a determinant-one matrix to a hyperbolic point is congruence on
its positive Hermitian matrix. -/
theorem form_action (a : SL) (p : Upper) :
    form (applyMatrix a p) = a.val * form p * a.valᴴ := by
  have nz : (denominator a p : ℂ)≠0 := by exact_mod_cast (denominator_pos a p).ne'
  have hh:=hne p
  have t : (a.val * form p * a.valᴴ) 1 1=(denominator a p:ℂ)/(p.val 2:ℂ) := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,sc]
    change ((a 1 0 * ((_+_)/_) + a 1 1 * (_/_))*_ + (a 1 0 * (_/_) + a 1 1*(1/_))*_)=_
    simp only [denominator,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,←Complex.mul_conj,map_add,map_mul]
    field_simp [hh]
    ring
  have s : (a.val * form p * a.valᴴ) 0 1=numerator a p/(p.val 2:ℂ) := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,sc]
    change ((a 0 0 * ((_+_)/_) + a 0 1 * (_/_))*_ + (a 0 0 * (_/_) + a 0 1*(1/_))*_)=_
    simp only [numerator,map_add,map_mul]
    field_simp [hh]
    ring
  apply form_eq (hermitian _) (isHermitian_mul_mul_conjTranspose _ (hermitian _))
  · simp [form_det,det_mul,det_conjTranspose]
  · rw [t]; change 1/((applyMatrix a p).val 2:ℂ)=_
    rw [apply_height,Complex.ofReal_div]; field_simp [hh,nz]
  · exact t ▸ div_ne_zero nz hh
  · rw [s]; change horizontal (applyMatrix a p) / ((applyMatrix a p).val 2:ℂ) = _
    rw [apply_xy,apply_height,Complex.ofReal_div]; field_simp [hh,nz]

@[simp] theorem apply_one (p : Upper) : applyMatrix 1 p=p := by
  apply form_injective
  simp [form_action]

theorem apply_mul (a b : SL) (p : Upper) : applyMatrix (a*b) p=applyMatrix a (applyMatrix b p) := by
  apply form_injective
  simp [form_action,Matrix.mul_assoc]

private theorem continuous_applyMatrix (a : SL) : Continuous (applyMatrix a) := by
  have coord (i : Fin 3) : Continuous fun p : Upper=>p.val i := (continuous_apply i).comp continuous_subtype_val
  have c : Continuous horizontal := (Complex.equivRealProdCLM.symm.continuous).comp ((coord 0).prodMk (coord 1))
  have row (i : Fin 2) : Continuous fun p : Upper=>a i 0*horizontal p+a i 1 :=
    (continuous_const.mul c).add continuous_const
  have d : Continuous (denominator a) := (Complex.continuous_normSq.comp (row 1)).add
    (continuous_const.mul ((coord 2).pow 2))
  have n : Continuous (numerator a) := ((row 0).mul (Complex.continuous_conj.comp (row 1))).add
    (continuous_const.mul ((Complex.continuous_ofReal.comp (coord 2)).pow 2))
  have xy := n.div (Complex.continuous_ofReal.comp d) (fun p=>show (denominator a p:ℂ)≠0 by exact_mod_cast (denominator_pos a p).ne')
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · exact Complex.continuous_re.comp xy
  · exact Complex.continuous_im.comp xy
  · exact (coord 2).div d (fun p=>(denominator_pos a p).ne')

def slAction : SL →* (Upper ≃ₜ Upper) where
  toFun a := {
    toFun := applyMatrix a
    invFun := applyMatrix a⁻¹
    left_inv := fun p=>by rw [←apply_mul,inv_mul_cancel,apply_one]
    right_inv := fun p=>by rw [←apply_mul,mul_inv_cancel,apply_one]
    continuous_toFun := continuous_applyMatrix a
    continuous_invFun := continuous_applyMatrix a⁻¹ }
  map_one' := Homeomorph.ext apply_one
  map_mul' a b := Homeomorph.ext (apply_mul a b)
end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius.form_action
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius.slAction
