module

public import Brunnian.Partner.Affine
public import Mathlib.Topology.Order.Compact

/-! # Compactness of the embedded round models -/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function
open scoped ContDiff

theorem continuous_sum (a b : ℕ) : Continuous (squareSum a b) := by
  apply continuous_finsetSum
  intro i _
  by_cases h : a ≤ i.val ∧ i.val < b <;> simp [h] <;> fun_prop

theorem smooth_sum (a b : ℕ) : ContDiff ℝ ∞ (squareSum a b) := by
  apply ContDiff.sum
  intro i _
  by_cases h : a ≤ i.val ∧ i.val < b <;> simp [h] <;> fun_prop

theorem closed_plane (n : ℕ) : IsClosed (plane n) := by
  have h : plane n = ⋂ i : Fin 10, ⋂ _ : n ≤ i.val, {x : V | x i = 0} := by
    ext x; simp [plane]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

theorem closed_disk (n : ℕ) : IsClosed (disk n) :=
  (closed_plane n).inter (isClosed_le (continuous_sum 0 n) continuous_const)

theorem closed_sphere (n : ℕ) : IsClosed (sphere n) :=
  (closed_plane (n+1)).inter (isClosed_eq (continuous_sum 0 (n+1)) continuous_const)

theorem disk_coord {n : ℕ} {x : V} (hx : x ∈ disk n) (i : Fin 10) : |x i| ≤ 1 := by
  by_cases hi : i.val < n
  · have he : x i ^ 2 ≤ squareSum 0 n x := by
      unfold squareSum
      have hs := Finset.single_le_sum (f := fun j : Fin 10 =>
        if 0 ≤ j.val ∧ j.val < n then x j ^ 2 else 0)
        (fun j _ => by split <;> positivity) (Finset.mem_univ i)
      simpa only [hi, Nat.zero_le, true_and, ↓reduceIte] using hs
    exact abs_le.mpr ⟨by nlinarith [he.trans hx.2], by nlinarith [he.trans hx.2]⟩
  · simp [hx.1 i (not_lt.mp hi)]

theorem compact_disk (n : ℕ) : IsCompact (disk n) := by
  apply (isCompact_Icc (a := fun _ : Fin 10 => (-1 : ℝ))
    (b := fun _ => 1)).of_isClosed_subset (closed_disk n)
  intro x hx
  exact ⟨fun i => (abs_le.mp (disk_coord hx i)).1, fun i => (abs_le.mp (disk_coord hx i)).2⟩

theorem compact_sphere (n : ℕ) : IsCompact (sphere n) :=
  (compact_disk (n+1)).of_isClosed_subset (closed_sphere n) (fun _ hx => ⟨hx.1, hx.2.le⟩)

end Brunnian.Relative

