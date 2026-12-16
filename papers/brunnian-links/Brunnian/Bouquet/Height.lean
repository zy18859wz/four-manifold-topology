module

public import Brunnian.Bouquet.Move

/-!
# Uniform control of the deformation at infinity

The maximum of the two orbit distances from the core is a proper
function. Dilation divides this distance by its positive denominator.
Thus a point mapping into a fixed compact subset of the chart
has uniformly bounded distance, tending to zero with the denominator.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set
open scoped OnePoint

variable {n m : ℕ} {i : Fin m} {p : Space n} {t : unitInterval}

def height (i : Fin m) (p : Space n) : ℝ :=
  max |p.1 - center i| |‖p.2‖ - 1|

theorem height_continuous (i : Fin m) : Continuous (height (n := n) i) := by
  unfold height
  fun_prop

theorem height_pos (i : Fin m) (ho : (p : OnePoint (Space n)) ∈ outside n m) :
    0 < height i p := by
  by_cases h : p.1 = center i
  · exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr (mem_outside.mp ho i h))) (le_max_right _ _)
  exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr h)) (le_max_left _ _)

theorem height_dilate (hs : 0 < factor i t p) :
    height i (dilate i (factor i t p) p) = height i p / factor i t p := by
  unfold height
  rw [dilate_offset,dilate_norm hs,radius,add_sub_cancel_left,abs_div,abs_div,abs_of_pos hs,
    max_div_div_right hs.le]

theorem height_bound (i : Fin m) {K : Set (Space n)} (h : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ K, height i p ≤ R := by
  obtain ⟨R,hR⟩ := (h.image (height_continuous i)).bddAbove
  exact ⟨max 0 R,le_max_left _ _,fun p hp =>
    le_trans (hR (mem_image_of_mem _ hp)) (le_max_right _ _)⟩

theorem height_proper (i : Fin m) (R : ℝ) :
    IsCompact {p : Space n | height i p ≤ R} := by
  apply (isCompact_closedBall (0 : Space n) (R + |center i| + 1)).of_isClosed_subset
    (isClosed_le (height_continuous i) continuous_const)
  intro p hp
  change max |p.1 - center i| |‖p.2‖ - 1| ≤ R at hp
  obtain ⟨l,r⟩ := max_le_iff.mp hp
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
  obtain ⟨a,b⟩ := abs_le.mp l
  rw [max_le_iff,abs_le]
  exact ⟨⟨by linarith [neg_le_abs (center i)],by linarith [le_abs_self (center i)]⟩,
    by linarith [(abs_le.mp r).2,abs_nonneg (center i)]⟩

theorem height_input {R : ℝ} (hs : 0 < factor i t p)
    (he : height i (dilate i (factor i t p) p) ≤ R) :
    height i p ≤ R * factor i t p := by
  rw [height_dilate hs] at he
  exact (div_le_iff₀ hs).mp he

end Brunnian.Bouquet
