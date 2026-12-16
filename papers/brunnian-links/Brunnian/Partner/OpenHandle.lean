module

public import Brunnian.Partner.Hemispheres

/-! # An explicit smooth chart on the open disk and the open handle -/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function Packing
open scoped ContDiff

namespace DiskChart

def den (n : ℕ) (a : ℝ) (x : V) := 1 + a * squareSum 0 n x
def move (n : ℕ) (a : ℝ) (x : V) : V := (√(den n a x))⁻¹ • x

variable {n : ℕ} {a : ℝ} {x : V} {A : Region}

theorem smooth_move (p : ∀ x ∈ A, 0 < den n a x) : SmoothOn (move n a) A := by
  have h : ContDiff ℝ ∞ (den n a) :=
    contDiff_const.add (contDiff_const.mul (Relative.smooth_sum _ _))
  intro x hx
  obtain ⟨U,hU,hxU,f,hf,e⟩ := (KnotUnits.Round.smooth_root h p).2 x hx
  exact ⟨U,hU,hxU,fun y => f y • y,hf.smul contDiffOn_id,
    fun _ hy => congrArg (· • _) (e hy)⟩

theorem positive (n : ℕ) (x : V) : 0 < den n 1 x := by
  rw [den,one_mul]
  exact add_pos_of_pos_of_nonneg one_pos (HalfCharts.nonneg _ _)

theorem pos_iff : 0 < den n (-1) x ↔ squareSum 0 n x < 1 := by
  rw [den,neg_one_mul,← sub_eq_add_neg,sub_pos]

theorem den_inv (p : 0 < den n a x) :
    den n (-a) (move n a x) = (den n a x)⁻¹ := by
  rw [den,move,squareSum_smul,inv_pow,Real.sq_sqrt p.le]
  field_simp
  unfold den
  ring

theorem undo (p : 0 < den n a x) : move n (-a) (move n a x) = x := by
  rw [move,den_inv p,Real.sqrt_inv,inv_inv,move,smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr p).ne',one_smul]

theorem diff (n : ℕ) : IsDiff (move n 1) (plane n) (inside n (disk n)) := by
  have h : MapsTo (move n 1) (plane n) (inside n (disk n)) := by
    intro x hx
    refine inside_disk_iff.mpr ⟨plane_smul hx _,pos_iff.mp ?_⟩
    rw [den_inv (positive _ _)]
    exact inv_pos.mpr (positive _ _)
  have j : ∀ x ∈ inside n (disk n), 0 < den n (-1) x :=
    fun _ hx => pos_iff.mpr (inside_disk_iff.mp hx).2
  refine ⟨⟨h,smooth_move (fun _ _ => positive _ _),move n (-1),
    fun _ _ => undo (positive _ _),(smooth_move j).mono h.image_subset⟩,?_⟩
  intro x hx
  exact ⟨move n (-1) x,plane_smul hx.1.1 _,by simpa only [neg_neg] using undo (j x hx)⟩

end DiskChart

theorem standard_open_handle : Diffeomorphic (int4 handle) cylinder := by
  symm
  rw [← prodCylinder,← ProductSphere.open_handle]
  exact ⟨_,change_diff (m := 2) (n := 3) (k := 2) (j := 3) (by decide) (by decide)
    (fun _ h => h.1) Subset.rfl (fun _ h => h.1) (fun _ h => h.1.1)
    (IsDiff.id (sphere 1)) (DiskChart.diff 3)⟩

end Brunnian
