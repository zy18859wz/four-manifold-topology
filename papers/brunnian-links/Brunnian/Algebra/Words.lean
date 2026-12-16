module

public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.Data.Fin.Basic

/-!
# Right-nested axis words

The generators are indexed by `Fin m`, starting with zero. The recursion keeps
the last letter as a singleton. In particular, when a single input vanishes,
the whole bracket vanishes, regardless of the target group.
-/

@[expose] public section

noncomputable section

namespace Brunnian

open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H] {m d : ℕ}

/-- Right-nested commutator. For one input this is the input itself. -/
def nestedCommutator : {n : ℕ} → (Fin n → G) → G
  | 0, _ => 1
  | 1, f => f 0
  | n + 2, f => ⁅f 0, nestedCommutator (n := n + 1) (fun j => f j.succ)⁆

theorem map_nestedCommutator (φ : G →* H) (f : Fin m → G) :
    φ (nestedCommutator f) = nestedCommutator (fun j => φ (f j)) := by
  cases m with
  | zero => simp [nestedCommutator]
  | succ n =>
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [nestedCommutator, map_commutatorElement, ih, nestedCommutator]

theorem nestedCommutator_eq_one (f : Fin m → G) (i : Fin m) (hi : f i = 1) :
    nestedCommutator f = 1 := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction n with
    | zero =>
      have hi0 : i = 0 := by omega
      rw [nestedCommutator, ← hi0, hi]
    | succ n ih =>
      rw [nestedCommutator]
      cases i using Fin.cases with
      | zero => rw [hi, commutatorElement_one_left]
      | succ i => rw [ih (fun j => f j.succ) i hi, commutatorElement_one_right]

/-- The axis word in (1.2), with the paper's convention for commutators. -/
def axisWord (p : Fin m → ℕ) : FreeGroup (Fin m) :=
  nestedCommutator (fun i => FreeGroup.of i ^ p i)

theorem axisWord_two (p : Fin 2 → ℕ) :
    axisWord p = ⁅FreeGroup.of (0 : Fin 2) ^ p 0, FreeGroup.of (1 : Fin 2) ^ p 1⁆ :=
  rfl

variable {p : Fin m → ℕ}

theorem map_axisWord (φ : FreeGroup (Fin m) →* G) :
    φ (axisWord p) = nestedCommutator (fun i => φ (FreeGroup.of i) ^ p i) := by
  simp only [axisWord, map_nestedCommutator, map_pow]

/-- This also applies to quotients, including the group after branched filling. -/
theorem axisWord_map_eq_one_of_pow (φ : FreeGroup (Fin m) →* G) (i : Fin m)
    (h : φ (FreeGroup.of i) ^ p i = 1) : φ (axisWord p) = 1 := by
  rw [map_axisWord]
  exact nestedCommutator_eq_one _ i h

/-- Any deletion, including simultaneous deletion of several components. -/
theorem axisWord_map_eq_one (φ : FreeGroup (Fin m) →* G) (i : Fin m)
    (h : φ (FreeGroup.of i) = 1) : φ (axisWord p) = 1 :=
  axisWord_map_eq_one_of_pow φ i (by rw [h, one_pow])

theorem axisWord_map_comm {A : Type*} [CommGroup A] (hm : 2 ≤ m)
    (φ : FreeGroup (Fin m) →* A) : φ (axisWord p) = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [map_axisWord, nestedCommutator, commutatorElement_eq_one_iff_mul_comm, mul_comm]

theorem axisWord_mem_commutator (hm : 2 ≤ m) :
    axisWord p ∈ commutator (FreeGroup (Fin m)) := by
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker]
  exact axisWord_map_comm hm _

/-- The easy direction of the one-generator filling test. -/
theorem axisWord_mem_normalClosure (i : Fin m) (hd : d ∣ p i) :
    axisWord p ∈ Subgroup.normalClosure {FreeGroup.of i ^ d} := by
  let N := Subgroup.normalClosure {FreeGroup.of i ^ d}
  let q := QuotientGroup.mk' N
  have hq : q (FreeGroup.of i ^ d) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  apply (QuotientGroup.eq_one_iff _).mp
  apply axisWord_map_eq_one_of_pow q i
  obtain ⟨k, hk⟩ := hd
  rw [hk, pow_mul, ← map_pow, hq, one_pow]

/-- Distinct meridians are distinct even if signs on first homology are forgotten. -/
theorem axisBasis_eq_of_signed {i j : Fin m}
    (h : Group.Abelianization.of (FreeGroup.of i) = Group.Abelianization.of (FreeGroup.of j) ∨
      Group.Abelianization.of (FreeGroup.of i) = (Group.Abelianization.of (FreeGroup.of j))⁻¹) : i = j := by
  by_contra hij
  let φ := FreeGroup.lift (fun k : Fin m => Multiplicative.ofAdd (if i = k then (1 : ℤ) else 0))
  rcases h with h | h <;>
    have h' := congrArg (fun x => (Group.Abelianization.lift φ x).toAdd) h <;>
    simp [φ, hij] at h'

end Brunnian
