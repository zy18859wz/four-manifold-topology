module

public import Brunnian.Bouquet.Speed

/-!
# The interiors and endpoints of the arcs

A finite interior point lies strictly between all present walls of
its strip. An endpoint is either on a wall or goes to infinity.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Topology Function
open scoped unitInterval

variable {n m : ℕ} {i : Fin m} {y u : ℝ} {t : I}

def phase (t : I) : ℝ := 2*t.val-1

theorem phase_continuous : Continuous phase := by unfold phase; fun_prop

@[simp] theorem phase_zero : phase 0 = -1 := by simp [phase]
@[simp] theorem phase_one : phase 1 = 1 := by simp [phase]; norm_num

theorem phase_injective : Injective phase := by
  intro t s e
  apply Subtype.ext
  unfold phase at e
  linarith

theorem phase_exists (h : -1 ≤ u ∧ u ≤ 1) : ∃ t : I, phase t = u := by
  refine ⟨⟨(u+1)/2,⟨by linarith [h.1],by linarith [h.2]⟩⟩,?_⟩
  simp only [phase]
  ring

theorem phase_bound (t : I) : |phase t| ≤ 1 := by
  rw [phase,abs_le]
  constructor <;> linarith [t.property.1,t.property.2]

theorem phase_open (a : t ≠ 0) (b : t ≠ 1) : |phase t| < 1 := by
  have h := abs_le.mp (phase_bound t)
  rw [abs_lt]
  exact ⟨lt_of_le_of_ne h.1 (fun e => a (phase_injective (e.symm.trans phase_zero.symm))),
    lt_of_le_of_ne h.2 (fun e => b (phase_injective (e.trans phase_one.symm)))⟩

theorem extend_interior (h : |u| < 1) :
    extend i u ∈ band i ∧ ¬ wall m (extend i u) := by
  have v : 0 < 1 - speed i u := sub_pos.mpr ((speed_le i u).trans_lt h)
  have hl (l : 0 < i.val) : center i - extend i u < 1 := by
    rw [extend,sub_add_cancel_left,← neg_div,div_lt_one v]
    rcases speed_left l u with e|e <;> linarith [(abs_lt.mp h).1]
  have hr (r : i.val+1 < m) : extend i u - center i < 1 := by
    rw [extend,add_sub_cancel_left,div_lt_one v]
    rcases speed_right r u with e|e <;> linarith [(abs_lt.mp h).2]
  have k : extend i u ∈ band i := ⟨fun l => (hl l).le, fun r => (hr r).le⟩
  refine ⟨k,fun w => ?_⟩
  rcases wall_edge k w with ⟨l,e⟩|⟨r,e⟩
  · exact (hl l).ne e
  · exact (hr r).ne e

theorem extend_left (h : speed i (-1) < 1) : wall m (extend i (-1)) := by
  have a : 0 < i.val := by
    by_contra e
    linarith [speed_missing_left e (-1)]
  have v : speed i (-1) = 0 := (speed_left a _).resolve_right
    (fun e => by linarith [speed_nonneg i (-1)])
  apply edge_wall (i := i)
  exact Or.inl ⟨a,by rw [extend,v]; ring⟩

theorem extend_right (h : speed i 1 < 1) : wall m (extend i 1) := by
  have a : i.val+1 < m := by
    by_contra e
    linarith [speed_missing_right e 1]
  have v : speed i 1 = 0 := (speed_right a _).resolve_right
    (fun e => by linarith [speed_nonneg i 1])
  apply edge_wall (i := i)
  exact Or.inr ⟨a,by rw [extend,v]; ring⟩

end Brunnian.Bouquet
