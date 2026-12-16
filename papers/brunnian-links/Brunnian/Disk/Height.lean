module

public import Brunnian.Disk.Collars

/-!
# A smooth rounded quadrant

Write x for squared normal radius minus R, and y for one minus squared
base radius. The variables u=x−y and v=x+y describe the quadrant by
v ≥ |u|. Increasing v to √(f(v²)) replaces |u| by the smooth function
√(f(u²)), with the modification supported arbitrarily close to zero.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube

open Set Function Fibers
open scoped ContDiff

def diffGap (R : ℝ) (z : V) := (fstSq z - R) - (1 - sndSq z)
def sumGap (R : ℝ) (z : V) := (fstSq z - R) + (1 - sndSq z)
def fstRadius (R u v : ℝ) := R + (v+u)/2
def sndRadius (u v : ℝ) := 1 - (v-u)/2

variable {R u v : ℝ} {z : V}

theorem diff_sm (R : ℝ) : ContDiff ℝ ∞ (diffGap R) :=
  (first_sm.sub contDiff_const).sub (contDiff_const.sub second_sm)

theorem sum_sm (R : ℝ) : ContDiff ℝ ∞ (sumGap R) :=
  (first_sm.sub contDiff_const).add (contDiff_const.sub second_sm)

theorem recover_first (R : ℝ) (z : V) : fstRadius R (diffGap R z) (sumGap R z) = fstSq z := by
  unfold fstRadius diffGap sumGap; ring

theorem recover_second (R : ℝ) (z : V) : sndRadius (diffGap R z) (sumGap R z) = sndSq z := by
  unfold sndRadius diffGap sumGap; ring

theorem recover_diff (h : fstSq z = fstRadius R u v) (k : sndSq z = sndRadius u v) :
    diffGap R z = u := by
  rw [diffGap,h,k]
  unfold fstRadius sndRadius
  ring

theorem recover_sum (h : fstSq z = fstRadius R u v) (k : sndSq z = sndRadius u v) :
    sumGap R z = v := by
  rw [sumGap,h,k]
  unfold fstRadius sndRadius
  ring

theorem quadrant (R : ℝ) (z : V) :
    |diffGap R z| ≤ sumGap R z ↔ R ≤ fstSq z ∧ sndSq z ≤ 1 := by
  rw [abs_le]
  unfold diffGap sumGap
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem quadrant_of_sharp (h : z ∈ sharp R) : |diffGap R z| ≤ sumGap R z :=
  (quadrant _ _).mpr ⟨h.2,(block_iff.mp h.1).2.2⟩

theorem gap_nonneg (h : z ∈ sharp R) : 0 ≤ sumGap R z :=
  (abs_nonneg _).trans (quadrant_of_sharp h)

theorem gap_zero (h : z ∈ sharp R) : sumGap R z = 0 ↔ z ∈ torus R := by
  unfold sumGap
  have b := (block_iff.mp h.1).2.2
  constructor
  · intro e
    exact ⟨h.1,by linarith [h.2],by linarith [h.2]⟩
  · intro e
    rw [e.2.1,e.2.2]; ring

theorem gap_base (h : z ∈ sharp R) (e : sndSq z = 0) : 1 ≤ sumGap R z := by
  rw [sumGap,e]; linarith [h.2]

theorem gap_first (h : z ∈ sharp R) : fstSq z ≤ R + sumGap R z := by
  rw [sumGap]; linarith [(block_iff.mp h.1).2.2]

structure Bend (R : ℝ) where
  p : Rise
  c : ℝ
  pos : 0 < R
  small : R+c < 1
  cut : 0 < c
  fixed : ∀ s, c^2 ≤ s → p.f s = s

namespace Bend

theorem exists_small (hp : 0 < R) {d : ℝ} (hd : 0 < d) (b : R+d < 1) :
    ∃ q : Bend R, q.c = d := by
  obtain ⟨s,hs,hs'⟩ := exists_between (show 0 < d^2 by positivity)
  obtain ⟨p,r,_,hr,fix⟩ := Rise.prescribed hs hs'
  exact ⟨⟨p,d,hp,b,hd,fun _ h => fix _ (hr.le.trans h)⟩,rfl⟩

variable (q : Bend R)

def up (s : ℝ) := √(q.p.f (s^2))
def down (s : ℝ) := √(q.p.g (s^2))

def rounded : Region := {z ∈ sharp R | q.up (diffGap R z) ≤ sumGap R z}
def crest : Region := {z ∈ q.rounded | sumGap R z = q.up 0}

theorem cut_lt : q.c < 1 := by linarith [q.pos,q.small]

theorem up_pos (s : ℝ) : 0 < q.up s := Real.sqrt_pos.mpr (q.p.pos (sq_nonneg _))

theorem sq_up (s : ℝ) : q.up s ^ 2 = q.p.f (s^2) :=
  Real.sq_sqrt (q.p.pos (sq_nonneg _)).le

theorem up_min (s : ℝ) : q.up 0 ≤ q.up s :=
  Real.sqrt_le_sqrt (q.p.mono.monotone (by simpa using sq_nonneg s))

theorem strict_min (hs : 0 < v) : q.up 0 < q.up v := by
  have m := q.p.mono (show (0:ℝ)^2 < v^2 by nlinarith)
  rw [← q.sq_up,← q.sq_up] at m
  nlinarith [q.up_pos 0,q.up_pos v]

theorem extensive (s : ℝ) : |s| ≤ q.up s :=
  (Real.sqrt_sq_eq_abs s).symm.le.trans (Real.sqrt_le_sqrt (q.p.grows _))

theorem same (hs : q.c ≤ v) : q.up v = v := by
  have p := q.cut.le.trans hs
  rw [up,q.fixed _ (by nlinarith [q.cut]),Real.sqrt_sq p]

theorem up_small (hv : 0 ≤ v) (h : v < q.c) : q.up v < q.c := by
  have m := q.p.mono (show v^2 < q.c^2 by nlinarith [q.cut])
  rw [q.fixed _ le_rfl,← q.sq_up] at m
  nlinarith [q.cut,q.up_pos v]

theorem up_smooth : ContDiff ℝ ∞ q.up :=
  (q.p.smooth.comp (contDiff_id.pow 2)).sqrt (fun s => (q.p.pos (sq_nonneg s)).ne')

theorem down_cont : Continuous q.down :=
  (q.p.inverse.continuous.comp (continuous_id.pow 2)).sqrt

theorem cancel_up (h : 0 ≤ v) : q.down (q.up v) = v := by
  rw [down,q.sq_up,q.p.left,Real.sqrt_sq h]

theorem square_ge (h : q.up u ≤ v) : q.p.f (u^2) ≤ v^2 := by
  rw [← q.sq_up]
  nlinarith [q.up_pos u]

theorem square_gt (h : q.up 0 < v) : q.p.f 0 < v^2 := by
  have a : q.up 0 ^ 2 < v^2 := by nlinarith [q.up_pos 0]
  rw [q.sq_up,zero_pow (by decide : 2 ≠ 0)] at a
  exact a

theorem down_ge (h : q.up u ≤ v) : |u| ≤ q.down v := by
  have k : q.p.f 0 ≤ v^2 :=
    (q.p.mono.monotone (sq_nonneg u)).trans (q.square_ge h)
  have e := q.p.mono.le_iff_le.mp ((q.square_ge h).trans_eq (q.p.right k).symm)
  exact (Real.sqrt_sq_eq_abs u).symm.le.trans (Real.sqrt_le_sqrt e)

theorem cancel_down (h : q.up 0 ≤ v) : q.up (q.down v) = v := by
  have k : q.p.f 0 ≤ v^2 := by simpa using q.square_ge h
  rw [up,down,Real.sq_sqrt (q.p.back_nonneg k),q.p.right k,Real.sqrt_sq
    ((q.up_pos 0).le.trans h)]

theorem down_le (h : q.up 0 ≤ v) : q.down v ≤ v :=
  (le_abs_self _).trans ((q.extensive _).trans_eq (q.cancel_down h))

theorem min_gap (h : z ∈ q.rounded) : q.up 0 ≤ sumGap R z :=
  (q.up_min _).trans h.2

theorem above_minimum (h : z ∈ q.rounded \ q.crest) : q.up 0 < sumGap R z :=
  (q.min_gap h.1).lt_of_ne (fun e => h.2 ⟨h.1,e.symm⟩)

theorem first_pos (q : Bend R) (h : z ∈ sharp R) : 0 < fstSq z := q.pos.trans_le h.2

theorem base_pos (q : Bend R) (h : z ∈ sharp R) (small : sumGap R z ≤ q.c) :
    0 < sndSq z := (second_nn _).lt_of_ne fun e =>
  (q.cut_lt.not_ge (le_trans (gap_base h e.symm) small))

end Bend
end Brunnian.Relative.Tube
