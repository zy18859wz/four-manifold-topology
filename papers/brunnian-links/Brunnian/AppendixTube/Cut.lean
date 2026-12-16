module

public import Brunnian.Level.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# A smooth defining function for the trimmed sublevel

The function a+b+√(a²+b²) defines the common sublevel of a and b.
The two zero sets are disjoint here. At a point with a < 0 and b = 0
its differential is exactly db, as follows by differentiating the
identity for the square of the norm.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube.Cut
open Set Function Topology Filter Appendix Manifold
open scoped Manifold ContDiff

def length (a b : ℝ) : ℝ := Real.sqrt (a*a+b*b)

theorem length_sq (a b : ℝ) : length a b * length a b = a*a+b*b := by
  rw [← sq,length,Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]

theorem length_left (a b : ℝ) : |a| ≤ length a b := by
  rw [← Real.sqrt_sq_eq_abs,length,sq]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_self_nonneg _))

theorem length_right (a b : ℝ) : |b| ≤ length a b := by
  rw [← Real.sqrt_sq_eq_abs,length,sq]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_self_nonneg _))

theorem length_zero {a : ℝ} (h : a < 0) : length a 0 = -a := by
  rw [length,mul_zero,add_zero,← sq,Real.sqrt_sq_eq_abs,abs_of_neg h]

theorem cut_le (a b : ℝ) : a+b+length a b+1 ≤ 1 ↔ a ≤ 0 ∧ b ≤ 0 := by
  constructor
  · intro h
    exact ⟨by linarith [(neg_le_abs b).trans (length_right a b)],
      by linarith [(neg_le_abs a).trans (length_left a b)]⟩
  rintro ⟨ha,hb⟩
  have k : length a b ≤ -(a+b) := by
    rw [length,Real.sqrt_le_iff]
    exact ⟨by linarith,by nlinarith [mul_nonneg_of_nonpos_of_nonpos ha hb]⟩
  linarith

theorem cut_eq {a b : ℝ} (sep : a = 0 → 0 < b) :
    a+b+length a b+1 = 1 ↔ a < 0 ∧ b = 0 := by
  constructor
  · intro h
    obtain ⟨u,v⟩ := (cut_le a b).mp h.le
    have m := lt_of_le_of_ne u (fun e => v.not_gt (sep e))
    have q : length a b = -(a+b) := by linarith
    have e := length_sq a b
    rw [q] at e
    exact ⟨m,(mul_eq_zero.mp (show a*b = 0 by nlinarith)).resolve_left m.ne⟩
  rintro ⟨h,rfl⟩
  rw [length_zero h]
  ring

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
  {a b : M → ℝ} {x : M}

def height (a b : M → ℝ) (x : M) := a x + b x + length (a x) (b x) + 1

theorem length_smooth (ha : ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ a)
    (hb : ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ b) (sep : ∀ x, a x = 0 → 0 < b x) :
    ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ (fun x => length (a x) (b x)) := by
  intro x
  have h : a x * a x + b x * b x ≠ 0 := by
    by_cases e : a x = 0
    · rw [e,mul_zero,zero_add]
      exact mul_ne_zero (sep x e).ne' (sep x e).ne'
    exact (add_pos_of_pos_of_nonneg (mul_self_pos.mpr e) (mul_self_nonneg _)).ne'
  have k : ContDiffAt ℝ ∞ Real.sqrt (a x * a x + b x * b x) := contDiffAt_id.sqrt h
  exact k.contMDiffAt.comp x (((ha.mul ha).add (hb.mul hb)) x)

theorem smooth (ha : ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ a)
    (hb : ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ b) (sep : ∀ x, a x = 0 → 0 < b x) :
    ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ (height a b) :=
  ((ha.add hb).add (length_smooth ha hb sep)).add contMDiff_const

theorem derivative (ha : ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ a)
    (hb : ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ b) (sep : ∀ x, a x = 0 → 0 < b x)
    (h : height a b x = 1) :
    mvfderiv (𝓡 d) (height a b) x = mvfderiv (𝓡 d) b x := by
  obtain ⟨p,q⟩ := (cut_eq (sep x)).mp h
  let c (y : M) := length (a y) (b y)
  have da := (ha x).mdifferentiableAt (by simp)
  have db := (hb x).mdifferentiableAt (by simp)
  have dc : MDifferentiableAt (𝓡 d) 𝓘(ℝ,ℝ) c x :=
    (length_smooth ha hb sep x).mdifferentiableAt (by simp)
  have e : (fun y => c y * c y) = fun y => a y * a y + b y * b y :=
    funext fun _ => length_sq _ _
  have k : c x = -a x := by unfold c; rw [q,length_zero p]
  ext v
  have m := congrArg (fun f : M → ℝ => mvfderiv (𝓡 d) f x v) e
  have aa : MDifferentiableAt (𝓡 d) 𝓘(ℝ,ℝ) (fun y => a y * a y) x := da.mul da
  have bb : MDifferentiableAt (𝓡 d) 𝓘(ℝ,ℝ) (fun y => b y * b y) x := db.mul db
  rw [mvfderiv_fun_mul dc dc,mvfderiv_fun_add aa bb,
    mvfderiv_fun_mul da da,mvfderiv_fun_mul db db] at m
  simp only [k,q,add_apply,smul_apply,
    smul_eq_mul,zero_mul] at m
  have z : mvfderiv (𝓡 d) c x v = -mvfderiv (𝓡 d) a x v := by
    apply mul_left_cancel₀ p.ne
    linarith
  change mvfderiv (𝓡 d) (fun y => a y + b y + c y + 1) x v = _
  have ab : MDifferentiableAt (𝓡 d) 𝓘(ℝ,ℝ) (fun y => a y + b y) x := da.add db
  have abc : MDifferentiableAt (𝓡 d) 𝓘(ℝ,ℝ) (fun y => a y + b y + c y) x := ab.add dc
  rw [mvfderiv_fun_add abc mdifferentiableAt_const,
    mvfderiv_fun_add ab dc,mvfderiv_fun_add da db,mvfderiv_const]
  simp only [add_apply,zero_apply,z]
  ring

end Brunnian.AppendixTube.Cut
