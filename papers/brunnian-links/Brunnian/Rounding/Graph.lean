module

public import Brunnian.Rounding.Interval
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Straightening the graph of the absolute value

An arbitrarily narrow supported homeomorphism carries the subgraph of
the absolute value to the subgraph of a smooth function. It is given by
an explicit ambient isotopy with jointly continuous inverse.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend

open Set Function Relative.Tube
open scoped ContDiff

structure Graph (d : ℝ) where
  pos : 0 < d
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  ge : ∀ x, |x| ≤ f x
  fixed : ∀ x, d/2 ≤ |x| → f x = |x|
  small : ∀ x, |x| < d/2 → f x < d/2

namespace Graph

variable {d t x y : ℝ}

theorem exists_graph (p : 0 < d) : Nonempty (Graph d) := by
  obtain ⟨s,hs,b⟩ := exists_between (show (0:ℝ) < (d/2)^2 by positivity)
  obtain ⟨q,r,_,hr,e⟩ := Rise.prescribed hs b
  let f (x : ℝ) := √(q.f (x^2))
  have a : ContDiff ℝ ∞ f := (q.smooth.comp (contDiff_id.pow 2)).sqrt
    (fun x => (q.pos (sq_nonneg x)).ne')
  refine ⟨⟨p,f,a,fun x => (Real.sqrt_sq_eq_abs x).symm.le.trans
    (Real.sqrt_le_sqrt (q.grows _)),?_,?_⟩⟩
  · intro x hx
    have z : (d/2)^2 ≤ x^2 := by nlinarith [sq_abs x]
    unfold f
    rw [e _ (hr.le.trans z),Real.sqrt_sq_eq_abs]
  · intro x hx
    have z : x^2 < (d/2)^2 := by nlinarith [sq_abs x,abs_nonneg x]
    have m := q.mono z
    rw [e _ hr.le] at m
    exact (Real.sqrt_lt' (by positivity)).mpr m

def low (d x : ℝ) := min |x| (d/2)
variable (q : Graph d)

def high (x : ℝ) := min (q.f x) (d/2)
def mid (t x : ℝ) := (1-t)*low d x + t*q.high x

def forward (t x y : ℝ) := send d (low d x) (q.mid t x) y
def backward (t x y : ℝ) := send d (q.mid t x) (low d x) y

include q in
theorem low_mem (x : ℝ) : low d x ∈ Ico 0 d :=
  ⟨le_min (abs_nonneg _) (by linarith [q.pos]),
    (min_le_right _ _).trans_lt (by linarith [q.pos])⟩

theorem mid_mem (ht : t ∈ Times) (x : ℝ) : q.mid t x ∈ Ico 0 d := by
  have a := q.low_mem x
  have b : q.high x ∈ Ico 0 d := ⟨le_min ((abs_nonneg _).trans (q.ge _))
    (by linarith [q.pos]),(min_le_right _ _).trans_lt (by linarith [q.pos])⟩
  exact convex_Ico _ _ a b (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem low_cont (d : ℝ) : Continuous (low d) := continuous_id.abs.min continuous_const

theorem mid_cont : Continuous (fun z : ℝ × ℝ => q.mid z.1 z.2) :=
  ((continuous_const.sub continuous_fst).mul ((low_cont _).comp continuous_snd)).add
    (continuous_fst.mul (((q.smooth.continuous.comp continuous_snd).min continuous_const)))

theorem start (x y : ℝ) : q.forward 0 x y = y := by simp [forward,mid,send_refl]

theorem inverse (ht : t ∈ Times) (x y : ℝ) : q.backward t x (q.forward t x y) = y :=
  send_inverse (q.low_mem _) (q.mid_mem ht _) _

theorem undo (ht : t ∈ Times) (x y : ℝ) : q.forward t x (q.backward t x y) = y :=
  send_inverse (q.mid_mem ht _) (q.low_mem _) _

theorem side (t : ℝ) (h : d/2 ≤ |x|) : q.mid t x = low d x := by
  rw [mid,high,q.fixed x h,low]
  ring

theorem fixed_beyond (t : ℝ) (h : d/2 ≤ |x| ∨ d ≤ |y|) : q.forward t x y = y := by
  rcases h with a|b
  · rw [forward,q.side t a,send_refl]
  · exact send_fixed (q.low_mem _) b

theorem limits (ht : t ∈ Times) (x : ℝ) (h : |y| ≤ d) :
    |q.forward t x y| ≤ d ∧ |q.backward t x y| ≤ d :=
  ⟨send_range (q.low_mem _) (q.mid_mem ht _) h,send_range (q.mid_mem ht _) (q.low_mem _) h⟩

theorem graph_test (x y : ℝ) :
    (q.forward 1 x y ≤ q.f x ↔ y ≤ |x|) ∧ (q.forward 1 x y = q.f x ↔ y = |x|) := by
  by_cases h : d/2 ≤ |x|
  · rw [q.fixed_beyond 1 (Or.inl h),q.fixed x h]
    exact ⟨Iff.rfl,Iff.rfl⟩
  have a : low d x = |x| := min_eq_left (le_of_not_ge h)
  have b : q.mid 1 x = q.f x := by
    simp [mid,high,min_eq_left (q.small x (lt_of_not_ge h)).le]
  rw [← b,← a]
  exact ⟨send_le (q.low_mem _) (q.mid_mem (right_mem_Icc.mpr zero_le_one) _),
    send_eq (q.low_mem _) (q.mid_mem (right_mem_Icc.mpr zero_le_one) _)⟩

end Graph
end Brunnian.Bing.Bend
