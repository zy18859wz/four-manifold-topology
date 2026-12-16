module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic.Linarith

/-!
# Collapsing a neighborhood of a point on the sphere

Use a cutoff on chord distance, followed by normalization. The same
formula applies to every higher sphere and to the complex unit circle.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet.WedgePi
open Set Function NormedSpace unitInterval

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "S" => Metric.sphere (0 : E) 1

def weight (a z : S) : ℝ := min 1 (max 0 (2 * (1-‖a.val-z.val‖)))

def move (a : S) (r : I × S) : E :=
  r.2.val + (r.1.val * weight a r.2) • (a.val - r.2.val)

theorem move_ne (a : S) (r : I × S) : move a r ≠ 0 := by
  have hu : ‖r.2.val‖ = 1 := mem_sphere_zero_iff_norm.mp r.2.property
  have h : ‖(r.1.val * weight a r.2) • (a.val - r.2.val)‖ < 1 := by
    by_cases s : ‖a.val - r.2.val‖ < 1
    · have e : 0 ≤ weight a r.2 := le_min zero_le_one (le_max_left _ _)
      rw [norm_smul,Real.norm_of_nonneg (mul_nonneg r.1.property.1 e)]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_right r.1.property.1
        (show weight a r.2 ≤ 1 from min_le_left _ _)).trans r.1.property.2)).trans_lt s
    have z : weight a r.2 = 0 := by
      rw [weight,max_eq_left (by linarith),min_eq_right zero_le_one]
    simp [z]
  intro e
  have p := eq_neg_of_add_eq_zero_left (show r.2.val +
      (r.1.val * weight a r.2) • (a.val - r.2.val) = 0 from e)
  rw [p,norm_neg] at hu
  exact h.ne hu

def collapse (a : S) : C(I × S,S) := by
  have h : Continuous (move a) := by unfold move weight;fun_prop
  exact ⟨fun r => ⟨NormedSpace.normalize (move a r),
      mem_sphere_zero_iff_norm.mpr (norm_normalize (move_ne a r))⟩,
    Continuous.subtype_mk
      ((h.norm.inv₀ (fun r => norm_ne_zero_iff.mpr (move_ne a r))).smul h) _⟩

theorem collapse_zero (a z : S) : collapse a (0,z) = z := by
  apply Subtype.ext
  change NormedSpace.normalize (move a (0,z)) = z.val
  rw [show move a (0,z) = z.val from by simp [move]]
  exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp z.property)

theorem collapse_base (a : S) (t : I) : collapse a (t,a) = a := by
  apply Subtype.ext
  change NormedSpace.normalize (move a (t,a)) = a.val
  rw [show move a (t,a) = a.val from by simp [move]]
  exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp a.property)

theorem collapse_ball (a z : S) (h : ‖a.val-z.val‖ < 1/2) : collapse a (1,z) = a := by
  have w : weight a z = 1 := min_eq_left (le_max_of_le_right (by linarith))
  apply Subtype.ext
  change NormedSpace.normalize (move a (1,z)) = a.val
  rw [show move a (1,z) = a.val from by simp [move,w]]
  exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp a.property)

end Brunnian.Bouquet.WedgePi
