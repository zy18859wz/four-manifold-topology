module

public import Brunnian.Partner.DiskEdges

/-!
# Explicit half-space charts of the disk

The fractional linear maps below identify the closed disk, minus a point
of its boundary, with the closed upper half-space. Taking the two opposite
poles gives an atlas in every positive dimension in the ambient model.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function
open scoped ContDiff

namespace HalfCharts

variable {n : ℕ} {x : V} {a b : ℝ}

def den (n : ℕ) (a : ℝ) (x : V) := 1 + 2*a*x 0 + squareSum 0 n x
def patch (n : ℕ) (a : ℝ) := {x : V | 0 < den n a x}

def fractional (n : ℕ) (a b : ℝ) (x : V) : V :=
  fun i => if i = 0 then b * (1 - squareSum 0 n x) / den n a x else 2 * x i / den n a x

theorem nonneg (n : ℕ) (x : V) : 0 ≤ squareSum 0 n x := by
  apply Finset.sum_nonneg
  intro i _
  split <;> positivity

theorem open_patch (n : ℕ) (a : ℝ) : IsOpen (patch n a) := by
  have h := Relative.continuous_sum 0 n
  apply isOpen_lt continuous_const
  unfold den
  fun_prop

theorem smooth_fractional (n : ℕ) (a b : ℝ) :
    SmoothOn (fractional n a b) (patch n a) := by
  have h := Relative.smooth_sum 0 n
  have hd : ContDiff ℝ ∞ (den n a) := by unfold den; fun_prop
  have hn : ∀ x ∈ patch n a, den n a x ≠ 0 := fun x hx =>
    (show 0 < den n a x from hx).ne'
  have hf : ContDiffOn ℝ ∞ (fractional n a b) (patch n a) := by
    apply contDiffOn_pi.mpr
    intro i
    unfold fractional
    split_ifs <;> exact ContDiffOn.div (by fun_prop) hd.contDiffOn hn
  exact fun _ hx => ⟨_,open_patch n a,hx,_,hf,fun _ _ => rfl⟩

theorem split_sum (hn : 1 ≤ n) (x : V) :
    squareSum 0 n x = x 0 ^ 2 + squareSum 1 n x := by
  have e : x 0 ^ 2 = ∑ i : Fin 10, if i = 0 then x 0 ^ 2 else 0 := by simp
  unfold squareSum
  rw [e,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = 0
  · subst i
    simp [show 0 < n by omega]
  · simp [h,show 1 ≤ i.val by omega]

theorem on_plane (hn : 1 ≤ n) (hx : x ∈ plane n) : fractional n a b x ∈ plane n := by
  intro i hi
  simp [fractional,show i ≠ 0 by omega,hx i hi]

theorem norm_tail (n : ℕ) (a b : ℝ) (x : V) :
    squareSum 1 n (fractional n a b x) = (2 / den n a x)^2 * squareSum 1 n x := by
  unfold squareSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 1 ≤ i.val ∧ i.val < n
  · simp only [h,true_and,↓reduceIte,fractional,show i ≠ 0 by omega]
    ring
  · simp [h]

theorem norm_fractional (hn : 1 ≤ n) (ha : a^2 = 1) (hb : b^2 = 1)
    (hx : 0 < den n a x) :
    squareSum 0 n (fractional n a b x) =
      (1 - 2*a*x 0 + squareSum 0 n x) / den n a x := by
  rw [split_sum hn,norm_tail]
  have e : squareSum 1 n x = squareSum 0 n x - x 0 ^ 2 := by
    rw [split_sum hn]
    ring
  rw [e]
  change (b * _ / _ )^2 + _ = _
  rw [div_pow,mul_pow b,hb,one_mul]
  field_simp
  unfold den
  linear_combination 4 * (x 0)^2 * ha

theorem inv_den (hn : 1 ≤ n) (ha : a^2 = 1) (hb : b^2 = 1)
    (hx : 0 < den n a x) :
    den n b (fractional n a b x) = 4 / den n a x := by
  change 1 + 2*b*(b*(1 - squareSum 0 n x) / den n a x) + _ = _
  rw [norm_fractional hn ha hb hx]
  field_simp
  unfold den
  linear_combination 2 * (1 - squareSum 0 n x) * hb

theorem undo (hn : 1 ≤ n) (ha : a^2 = 1) (hb : b^2 = 1)
    (hx : 0 < den n a x) :
    fractional n b a (fractional n a b x) = x := by
  funext i
  by_cases hi : i = 0
  · subst i
    change a * (1 - squareSum 0 n (fractional n a b x)) / den n b (fractional n a b x) = x 0
    rw [norm_fractional hn ha hb hx,inv_den hn ha hb hx]
    field_simp
    unfold den
    linear_combination 4 * x 0 * ha
  · change (if i = 0 then _ else 2 * fractional n a b x i / den n b (fractional n a b x)) = _
    rw [ite_eq_right hi,inv_den hn ha hb hx]
    simp only [fractional,hi,↓reduceIte]
    field_simp
    ring

theorem from_disk (hn : 1 ≤ n) (a : ℝ) :
    MapsTo (fractional n a 1) (disk n ∩ patch n a) (half n) := by
  intro x hx
  exact ⟨on_plane hn hx.1.1,div_nonneg
    (mul_nonneg zero_le_one (sub_nonneg.mpr hx.1.2)) (le_of_lt hx.2)⟩

theorem to_disk (hn : 1 ≤ n) (ha : a^2 = 1) :
    MapsTo (fractional n 1 a) (half n) (disk n ∩ patch n a) := by
  intro x hx
  have he : 0 < den n 1 x := by unfold den; linarith [hx.2,nonneg n x]
  have hb : (1 : ℝ)^2 = 1 := by norm_num
  refine ⟨⟨on_plane hn hx.1,?_⟩,?_⟩
  · rw [norm_fractional hn hb ha he,div_le_one he]
    unfold den
    linarith [hx.2]
  · exact show 0 < den n a (fractional n 1 a x) by
      rw [inv_den hn hb ha he]
      positivity

theorem chart (hn : 1 ≤ n) (ha : a^2 = 1) :
    IsDiff (fractional n a 1) (disk n ∩ patch n a) (half n) := by
  have hb : (1 : ℝ)^2 = 1 := by norm_num
  have he : ∀ y ∈ half n, 0 < den n 1 y := by
    intro y hy
    unfold den
    linarith [hy.2,nonneg n y]
  refine ⟨⟨from_disk hn a,(smooth_fractional n a 1).mono inter_subset_right,
    fractional n 1 a,fun _ hx => undo hn ha hb hx.2,
    (smooth_fractional n 1 a).mono ?_⟩,?_⟩
  · exact fun y hy => he y ((from_disk hn a).image_subset hy)
  · exact fun y hy => ⟨_,to_disk hn ha hy,undo hn hb ha (he y hy)⟩

end HalfCharts

open HalfCharts in
theorem manifold_disk {n : ℕ} (hn : 1 ≤ n) (hmax : n ≤ 10) : ManifoldDim n (disk n) := by
  refine ⟨hn,hmax,fun x _ => ?_⟩
  have h : ∃ a : ℝ, a^2 = 1 ∧ 0 < den n a x := by
    by_cases h : 0 ≤ x 0
    · exact ⟨1,by norm_num,by unfold den; linarith [nonneg n x]⟩
    · exact ⟨-1,by norm_num,by unfold den; linarith [nonneg n x]⟩
  obtain ⟨a,ha,hx⟩ := h
  refine ⟨patch n a,univ,open_patch _ _,isOpen_univ,hx,?_⟩
  rw [inter_univ]
  exact ⟨_,chart hn ha⟩

end Brunnian
