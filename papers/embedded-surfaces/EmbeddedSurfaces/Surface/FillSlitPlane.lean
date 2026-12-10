import EmbeddedSurfaces.Surface.FillStraightening
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Real coordinates of the square root on a plane slit along a closed ray. -/
noncomputable section
open Set Function Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed.FillChain.SlitPlane

def model (c : ℝ) := {q : Plane | q.1<c ∨ q.2≠0}
variable {c : ℝ}

def radial (s v : ℝ) := Real.sqrt (s^2+v^2)
def half (s v : ℝ) := Real.sqrt ((radial s v-s)/2)

private theorem half_pos {s v : ℝ} (h : s<0 ∨ v≠0) : 0<half s v := by
  apply Real.sqrt_pos.mpr; apply div_pos _ (by norm_num); apply sub_pos.mpr
  rcases h with l|ne
  · exact l.trans_le (Real.sqrt_nonneg _)
  · have hr:=Real.sq_sqrt (add_nonneg (sq_nonneg s) (sq_nonneg v))
    change (radial s v)^2=s^2+v^2 at hr
    have habs : |s| < |radial s v| := sq_lt_sq.mp (by nlinarith [sq_pos_of_ne_zero ne])
    rw [abs_of_nonneg (show 0≤radial s v from Real.sqrt_nonneg _)] at habs
    exact (le_abs_self _).trans_lt habs

private theorem half_square {s v : ℝ} (h : s<0 ∨ v≠0) : (half s v)^2=(radial s v-s)/2 :=
  Real.sq_sqrt (Real.sqrt_pos.mp (half_pos h)).le

def toSlit (c : ℝ) (w : Plane) : model c :=
  ⟨(c+w.2^2-(Real.exp w.1)^2,2*Real.exp w.1*w.2),by
    by_cases e : w.2=0
    · left; rw [e]; nlinarith [sq_pos_of_pos (Real.exp_pos w.1)]
    · exact Or.inr (mul_ne_zero (mul_ne_zero (by norm_num) (Real.exp_ne_zero _)) e)⟩

private theorem admissible (q : model c) : q.val.1-c<0 ∨ q.val.2≠0 := q.property.imp sub_neg.mpr id
def fromSlit (q : model c) : Plane :=
  let a:=half (q.val.1-c) q.val.2
  (Real.log a,q.val.2/(2*a))

private theorem half_inverse {a v : ℝ} (ha : 0<a) :
    half (v^2-a^2) (2*a*v)=a := by
  have sum : (v^2-a^2)^2+(2*a*v)^2=(v^2+a^2)^2 := by ring
  unfold half radial
  rw [sum,Real.sqrt_sq (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    show (v^2+a^2-(v^2-a^2))/2=a^2 by ring,Real.sqrt_sq ha.le]

private theorem recover {s v : ℝ} (h : s<0 ∨ v≠0) : (v/(2*half s v))^2-(half s v)^2=s := by
  have sqr := Real.sq_sqrt (add_nonneg (sq_nonneg s) (sq_nonneg v))
  change (radial s v)^2=s^2+v^2 at sqr
  have ha:=(half_pos h).ne'
  field_simp
  have hh:=half_square h
  nlinarith [congrArg (fun u : ℝ => u^2) hh,congrArg (fun u : ℝ => u*s) hh]

def equivalence (c : ℝ) : model c ≃ₜ Plane where
  toFun := fromSlit
  invFun := toSlit c
  left_inv q := by
    apply Subtype.ext
    let a:=half (q.val.1-c) q.val.2
    have h:=half_pos (admissible q)
    change (c+(q.val.2/(2*a))^2-(Real.exp (Real.log a))^2,2*Real.exp (Real.log a)*(q.val.2/(2*a)))=q.val
    rw [Real.exp_log h]
    apply Prod.ext
    · change c+(q.val.2/(2*a))^2-a^2=q.val.1
      have eqn:=recover (admissible q)
      change (q.val.2/(2*a))^2-a^2=q.val.1-c at eqn
      linarith
    · change 2*a*(q.val.2/(2*a))=q.val.2
      field_simp [show a≠0 from h.ne']
  right_inv w := by
    let a:=Real.exp w.1
    change (Real.log (half (c+w.2^2-a^2-c) (2*a*w.2)), (2*a*w.2)/(2*half (c+w.2^2-a^2-c) (2*a*w.2)))=w
    rw [show c+w.2^2-a^2-c=w.2^2-a^2 by ring,half_inverse (Real.exp_pos _),Real.log_exp]
    apply Prod.ext
    · rfl
    · change 2*a*w.2/(2*a)=w.2
      field_simp [show a≠0 from Real.exp_ne_zero _]
  continuous_toFun := by
    have a : Continuous (fun q : model c => half (q.val.1-c) q.val.2) := by unfold half radial; fun_prop
    exact (a.log fun q => (half_pos (admissible q)).ne').prodMk ((show Continuous (fun q : model c => q.val.2) by fun_prop).div (continuous_const.mul a)
      (fun q => mul_ne_zero (by norm_num) (half_pos (admissible q)).ne'))
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop
end EmbeddedSurfaces.Geometry.Seed.FillChain.SlitPlane
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.SlitPlane.equivalence
