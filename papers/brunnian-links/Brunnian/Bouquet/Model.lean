module

public import Brunnian.Appendix.Geometry
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Parallel standard disks and their exterior

The horizontal axis in the affine chart has one even coordinate for
each sphere. The intervening odd coordinates give disjoint hyperplanes.
All their compactifications meet the compactified axis at infinity.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Function Appendix
open scoped OnePoint

abbrev Space (n : ℕ) := ℝ × E (n+1)

def center {m : ℕ} (i : Fin m) : ℝ := 2 * (i.val : ℝ)

def outside (n m : ℕ) : Set (OnePoint (Space n)) :=
  (⋃ i : Fin m, (fun u : E (n+1) => (↑(center i,u) : OnePoint (Space n))) ''
    Metric.sphere 0 1)ᶜ

variable {n m : ℕ} {i j : Fin m} {p : Space n}

theorem center_mono (h : i < j) : center i + 2 ≤ center j := by
  have k : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  unfold center
  linarith

theorem center_inj {i j : Fin m} (h : center i = center j) : i = j := by
  rcases lt_trichotomy i j with a|a|a
  · linarith [center_mono a]
  · exact a
  · linarith [center_mono a]

@[simp] theorem infinity_mem (n m : ℕ) : ∞ ∈ outside n m := by
  simp [outside]

theorem mem_outside :
    (p : OnePoint (Space n)) ∈ outside n m ↔
      ∀ i : Fin m, p.1 = center i → ‖p.2‖ ≠ 1 := by
  constructor
  · intro h i he ht
    exact h (mem_iUnion.mpr ⟨i,p.2,mem_sphere_zero_iff_norm.mpr ht,
      congrArg OnePoint.some (Prod.ext he.symm rfl)⟩)
  · intro h e
    obtain ⟨i,y,hy,he⟩ := mem_iUnion.mp e
    obtain rfl : (center i,y) = p := OnePoint.coe_injective he
    exact h i rfl (mem_sphere_zero_iff_norm.mp hy)

end Brunnian.Bouquet
