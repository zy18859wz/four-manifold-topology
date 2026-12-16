module

public import Brunnian.Relative.Product

/-!
# The radial interpolation of the rounded product disks

For a point q in the open base with squared norm u, express its horizontal
coordinate in the hemisphere as q times the square root of a quadratic
polynomial in height. Flatten the polynomial by varying δ from one to zero.
At every height the squared horizontal norm increases strictly with u.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Fibers

open Set Function

def a (δ : ℝ) := 1-δ/2
def b (δ u : ℝ) := δ * (1 + 1/(1-u))
def c (δ u : ℝ) := δ * (1/2 + 1/(1-u))
def weight (δ u h : ℝ) := a δ + b δ u * h + c δ u * h^2

def quad (δ u : ℝ) := 1 + u * c δ u
def lin (δ u : ℝ) := u * b δ u
def rhs (δ u : ℝ) := 1 - u * a δ
def rad (δ u : ℝ) := lin δ u ^ 2 + 4 * quad δ u * rhs δ u
def peak (δ u : ℝ) := 2 * rhs δ u / (lin δ u + √(rad δ u))
def fiberSq (δ u t : ℝ) := quad δ u * peak δ u ^ 2 + lin δ u * peak δ u / (1+t)

structure Good (δ u : ℝ) : Prop where
  time : δ ∈ Times
  nonneg : 0 ≤ u
  small : u < 1

variable {δ u v h t : ℝ}

namespace Good
variable (G : Good δ u)
include G

theorem a_pos : 0 < a δ := by unfold a; linarith [G.time.2]

theorem b_nonneg : 0 ≤ b δ u := by
  have h := G.time.1
  have p := sub_pos.mpr G.small
  unfold b
  positivity

theorem c_nonneg : 0 ≤ c δ u := by
  have h := G.time.1
  have p := sub_pos.mpr G.small
  unfold c
  positivity

theorem weight_pos (hh : 0 ≤ h) : 0 < weight δ u h := by
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg G.a_pos (mul_nonneg G.b_nonneg hh))
    (mul_nonneg G.c_nonneg (sq_nonneg _))

theorem step (G' : Good δ v) (hu : u < v) (hh : 0 ≤ h) :
    u * weight δ u h < v * weight δ v h := by
  have he : 1/(1-u) ≤ 1/(1-v) :=
    one_div_le_one_div_of_le (sub_pos.mpr G'.small) (by linarith)
  have hb : b δ u ≤ b δ v := by
    unfold b
    exact mul_le_mul_of_nonneg_left (by linarith) G.time.1
  have hc : c δ u ≤ c δ v := by
    unfold c
    exact mul_le_mul_of_nonneg_left (by linarith) G.time.1
  have hw : weight δ u h ≤ weight δ v h :=
    add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb hh))
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  exact (mul_lt_mul_of_pos_right hu (G.weight_pos hh)).trans_le
    (mul_le_mul_of_nonneg_left hw G'.nonneg)

theorem quad_pos : 0 < quad δ u :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg G.nonneg G.c_nonneg)

theorem lin_nonneg : 0 ≤ lin δ u := mul_nonneg G.nonneg G.b_nonneg

theorem rhs_pos : 0 < rhs δ u := by
  unfold rhs a
  nlinarith [G.small,mul_nonneg G.nonneg G.time.1]

theorem rad_pos : 0 < rad δ u := by
  have h := G.quad_pos
  have k := G.rhs_pos
  unfold rad
  positivity

theorem denom_pos : 0 < lin δ u + √(rad δ u) :=
  add_pos_of_nonneg_of_pos G.lin_nonneg (Real.sqrt_pos.mpr G.rad_pos)

theorem peak_pos : 0 < peak δ u :=
  div_pos (mul_pos (by norm_num) G.rhs_pos) G.denom_pos

theorem peak_eq :
    quad δ u * peak δ u ^ 2 + lin δ u * peak δ u = rhs δ u := by
  have hn := G.denom_pos.ne'
  have hs : √(rad δ u)^2 = lin δ u ^ 2 + 4 * quad δ u * rhs δ u := Real.sq_sqrt G.rad_pos.le
  unfold peak
  field_simp
  linear_combination -rhs δ u * hs

theorem fiber_pos (ht : 0 ≤ t) : 0 < fiberSq δ u t := by
  have p := G.peak_pos
  have q := G.quad_pos
  have l := G.lin_nonneg
  unfold fiberSq
  positivity

theorem gap (ht : 0 ≤ t) :
    1 - u * weight δ u (peak δ u * t) - (peak δ u * t)^2 =
      fiberSq δ u t * (1-t^2) := by
  have hin : 0 < 1+t := by linarith
  have eq : 1 - u * weight δ u (peak δ u * t) - (peak δ u * t)^2 =
      rhs δ u - quad δ u * (peak δ u * t)^2 - lin δ u * (peak δ u * t) := by
    unfold weight quad lin rhs
    ring
  rw [eq,← G.peak_eq,fiberSq]
  field_simp
  ring

end Good

theorem weight_one (u h : ℝ) :
    weight 1 u h = (1+h)^2/2 + (1+h)*h/(1-u) := by
  unfold weight a b c
  ring

@[simp] theorem weight_zero (u h : ℝ) : weight 0 u h = 1 := by
  simp [weight,a,b,c]

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {d f t : E → ℝ}

structure Vary (S : Set E) (d f : E → ℝ) : Prop where
  sd : SmoothOn d S
  sf : SmoothOn f S
  good : ∀ x ∈ S, Good (d x) (f x)

namespace Vary

variable (p : Vary S d f)
include p

theorem sa : SmoothOn (fun x => a (d x)) S :=
  (SmoothOn.const 1).sub (p.sd.div (.const 2) (by intros; norm_num))

theorem inv : SmoothOn (fun x => 1/(1-f x)) S :=
  (SmoothOn.const 1).div ((SmoothOn.const 1).sub p.sf)
    (fun x hx => sub_pos.mpr (p.good x hx).small)

theorem sb : SmoothOn (fun x => b (d x) (f x)) S :=
  p.sd.mul ((SmoothOn.const 1).add p.inv)

theorem sc : SmoothOn (fun x => c (d x) (f x)) S :=
  p.sd.mul ((SmoothOn.const (1/2)).add p.inv)

theorem sqr : SmoothOn (fun x => quad (d x) (f x)) S :=
  (SmoothOn.const 1).add (p.sf.mul p.sc)

theorem sl : SmoothOn (fun x => lin (d x) (f x)) S := p.sf.mul p.sb

theorem sr : SmoothOn (fun x => rhs (d x) (f x)) S := (SmoothOn.const 1).sub (p.sf.mul p.sa)

theorem sp : SmoothOn (fun x => peak (d x) (f x)) S := by
  have e := ((p.sl.pow 2).add (((SmoothOn.const 4).mul p.sqr).mul p.sr)).sqrt
    (fun x hx => (p.good x hx).rad_pos)
  exact ((SmoothOn.const 2).mul p.sr).div (p.sl.add e)
    (fun x hx => (p.good x hx).denom_pos)

theorem sw (ht : SmoothOn t S) (hp : ∀ x ∈ S, 0 ≤ t x) :
    SmoothOn (fun x => √(weight (d x) (f x) (t x))) S :=
  ((p.sa.add (p.sb.mul ht)).add (p.sc.mul (ht.pow 2))).sqrt
    (fun x hx => (p.good x hx).weight_pos (hp x hx))

theorem sy (ht : SmoothOn t S) (hp : ∀ x ∈ S, 0 ≤ t x) :
    SmoothOn (fun x => √(fiberSq (d x) (f x) (t x))) S := by
  have e := (p.sl.mul p.sp).div ((SmoothOn.const 1).add ht)
    (fun x hx => add_pos_of_pos_of_nonneg one_pos (hp x hx))
  exact ((p.sqr.mul (p.sp.pow 2)).add e).sqrt (fun x hx => (p.good x hx).fiber_pos (hp x hx))

end Vary
end Smooth

end Brunnian.Relative.Fibers
