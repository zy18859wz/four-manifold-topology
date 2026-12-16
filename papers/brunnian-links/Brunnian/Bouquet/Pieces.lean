module

public import Brunnian.Bouquet.Strips

/-!
# The separating spheres and the compactified axis

The full skeleton consists of the compactified axis together with one
compactified vertical hyperplane per wall. All sets below contain infinity.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set
open scoped OnePoint

def strip {m : ℕ} (n : ℕ) (i : Fin m) : Set (OnePoint (Space n)) :=
  {z | z.elim True fun p => p.1 ∈ band i}

def bars (n m : ℕ) : Set (OnePoint (Space n)) :=
  {z | z.elim True fun p => wall m p.1}

def skeleton (n m : ℕ) : Set (OnePoint (Space n)) :=
  {z | z.elim True fun p => p.2 = 0 ∨ wall m p.1}

variable {n m : ℕ} {i j : Fin m} {p : Space n} {z : OnePoint (Space n)}

@[simp] theorem strip_infty (n : ℕ) (i : Fin m) : ∞ ∈ strip n i := trivial
@[simp] theorem bars_infty (n m : ℕ) : ∞ ∈ bars n m := trivial
@[simp] theorem skeleton_infty (n m : ℕ) : ∞ ∈ skeleton n m := trivial

@[simp] theorem strip_some : ↑p ∈ strip n i ↔ p.1 ∈ band i := Iff.rfl
@[simp] theorem bars_some : ↑p ∈ bars n m ↔ wall m p.1 := Iff.rfl
@[simp] theorem skeleton_some :
    ↑p ∈ skeleton n m ↔ p.2 = 0 ∨ wall m p.1 := Iff.rfl

theorem strip_cover (hm : 0 < m) (z : OnePoint (Space n)) :
    ∃ i : Fin m, z ∈ strip n i := by
  induction z using OnePoint.rec with
  | infty => exact ⟨⟨0,hm⟩,trivial⟩
  | coe p => exact band_cover hm p.1

theorem strip_overlap (h : z ∈ strip n i) (k : z ∈ strip n j) (hne : i ≠ j) :
    z ∈ bars n m := by
  induction z using OnePoint.rec with
  | infty => trivial
  | coe p => exact bars_some.mpr (edge_wall (band_overlap (strip_some.mp h) (strip_some.mp k) hne))

theorem bars_subset (n m : ℕ) : bars n m ⊆ skeleton n m := by
  intro x h
  induction x using OnePoint.rec with
  | infty => trivial
  | coe p => exact skeleton_some.mpr (.inr (bars_some.mp h))

theorem skeleton_subset (n m : ℕ) : skeleton n m ⊆ outside n m := by
  intro x h
  induction x using OnePoint.rec with
  | infty => exact infinity_mem n m
  | coe p =>
    apply mem_outside.mpr
    intro i e
    rcases skeleton_some.mp h with u|w
    · simp [u]
    exact (center_off_wall i (e ▸ w)).elim

theorem strip_closed (n : ℕ) (i : Fin m) : IsClosed (strip n i) := by
  rw [OnePoint.isClosed_iff_of_mem (strip_infty ..)]
  exact (closed_band i).preimage continuous_fst

theorem wall_closed (m : ℕ) : IsClosed {x | wall m x} := by
  have e : {x | wall m x} = ⋃ i : Fin (m-1), {divider (m := m) i} := by
    ext
    simp [wall,eq_comm]
  rw [e]
  exact isClosed_iUnion_of_finite fun _ => isClosed_singleton

theorem bars_closed (n m : ℕ) : IsClosed (bars n m) := by
  rw [OnePoint.isClosed_iff_of_mem (bars_infty ..)]
  exact (wall_closed m).preimage continuous_fst

theorem skeleton_closed (n m : ℕ) : IsClosed (skeleton n m) := by
  rw [OnePoint.isClosed_iff_of_mem (skeleton_infty ..)]
  exact (isClosed_singleton.preimage continuous_snd).union ((wall_closed m).preimage continuous_fst)

instance (n m : ℕ) : CompactSpace (bars n m) :=
  isCompact_iff_compactSpace.mp (bars_closed n m).isCompact

instance (n m : ℕ) : CompactSpace (skeleton n m) :=
  isCompact_iff_compactSpace.mp (skeleton_closed n m).isCompact

end Brunnian.Bouquet
