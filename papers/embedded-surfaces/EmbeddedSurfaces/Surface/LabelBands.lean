import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! The full oriented rotation system of the two disks and 2h+1 bands
in the spanning-arc construction of §12. The boundary permutation is
transitive and the oriented label-preserving dart automorphism group is trivial. -/
namespace EmbeddedSurfaces.LabelBands
variable (h : ℕ)
abbrev Label := ZMod (2*h+1)
abbrev Dart := Bool × Label h

/-- Switch to the other end of a band. -/
def reverse (d : Dart h) : Dart h := (!d.1,d.2)

/-- Successor at the disk boundary, in the induced ribbon orientation. -/
def rotate : Dart h → Dart h
  | (false,i) => (false,i+1)
  | (true,i) => (true,i-2)

/-- Boundary traversal first crosses the band then advances to the next band. -/
def face (d : Dart h) := rotate h (reverse h d)

theorem two_steps (d : Dart h) :
    face h (face h d) = (d.1,d.2-1) := by
  rcases d with ⟨b,i⟩
  cases b <;> simp [face,reverse,rotate] <;> ring

theorem even_steps (d : Dart h) (k : ℕ) :
    (face h)^[2*k] d = (d.1,d.2-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm,Function.iterate_add_apply,ih]
    change face h (face h (d.1, d.2 - ↑k)) = _
    rw [two_steps]
    simp
    ring

private theorem same_disk (b : Bool) (i j : Label h) :
    ∃ k : ℕ, (face h)^[k] (b,i) = (b,j) := by
  refine ⟨2*(i-j).val, ?_⟩
  rw [even_steps,ZMod.natCast_zmod_val]
  simp

/-- All band sides lie in a single boundary cycle. -/
theorem one_face (a b : Dart h) : ∃ k : ℕ, (face h)^[k] a = b := by
  rcases a with ⟨u,i⟩
  rcases b with ⟨v,j⟩
  by_cases he : u = v
  · subst v; exact same_disk h u i j
  · have side : (face h (u,i)).1 = v := by cases u <;> cases v <;> simp_all [face,reverse,rotate]
    obtain ⟨k,hk⟩ := same_disk h v (face h (u,i)).2 j
    refine ⟨k+1, ?_⟩
    rw [Function.iterate_succ_apply]
    simpa [←side] using hk

/-- A label-preserving permutation commuting with the oriented rotations
fixes every dart. In particular it cannot exchange the two boundary circles. -/
theorem rigid {h : ℕ} (hh : 2 ≤ h) (p : Equiv.Perm (Dart h))
    (labels : ∀ d, (p d).2 = d.2) (order : ∀ d, p (rotate h d) = rotate h (p d)) :
    p = 1 := by
  have distinct (i : Label h) : i+1 ≠ i-2 := by
    intro hi
    have e : (3 : ZMod (2*h+1)) = 0 := calc
      3 = (i+1) - (i-2) := by ring
      _ = 0 := sub_eq_zero.mpr hi
    exact (by omega : ¬2*h+1 ≤ 3) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 _).mp e))
  apply Equiv.ext
  intro d
  obtain ⟨b,i⟩ := d
  generalize ep : p (b,i) = q
  rcases q with ⟨t,j⟩
  have hj := labels (b,i)
  rw [ep] at hj
  change j=i at hj
  subst j
  have ho := (labels (rotate h (b,i))).symm.trans (congrArg Prod.snd (order (b,i)))
  rw [ep] at ho
  cases b <;> cases t
  · rfl
  · exact False.elim (distinct i ho)
  · exact False.elim (distinct i ho.symm)
  · rfl

end EmbeddedSurfaces.LabelBands
