module

public import Brunnian.Pinch.Collapse
public import Brunnian.Pinch.Lift

/-!
# Paths from one basepoint to all meridians

The straight approach travels at radius 2 − t. Thus it stays
outside the unit cylinder until its endpoint, and the collapse
is constant along the entire approach. The loop then goes once
around the origin in the transverse chart.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Pinch
open Set Function Filter Topology unitInterval Appendix Bouquet
open scoped OnePoint

variable {n m : ℕ}

def home (n m : ℕ) : ↥(outside n m) :=
  ⟨↑((0,(2 : ℝ) • ray (0 : E n)) : Space n),mem_outside.mpr fun i _ => by
    norm_num [norm_smul]⟩

theorem collapse_home (n m : ℕ) :
    collapse n m (home n m) = Wedge.base () (Fin m) () := by
  refine collapse_outer (home n m).property ?_
  norm_num [norm_smul]

def foot (n : ℕ) (i : Fin m) : ↥(outside n m) :=
  ⟨↑(tube n i (0,1,0)),(tube_outside i _ _ _).mpr (by simp)⟩

def approach (n : ℕ) (i : Fin m) (t : I) : Space n :=
  (t.val * (center i - compress 1),(2 - t.val) • ray (0 : E n))

theorem approach_norm (n : ℕ) (i : Fin m) (t : I) : ‖(approach n i t).2‖ = 2 - t.val := by
  change ‖(2 - t.val) • ray (0 : E n)‖ = _
  rw [norm_smul,ray_norm,mul_one,Real.norm_eq_abs,abs_of_nonneg (by linarith [t.property.2])]

@[simp] theorem approach_one (n : ℕ) (i : Fin m) :
    approach n i 1 = tube n i (0,1,0) := by
  simp [approach,tube,tubeVector]
  norm_num

theorem approach_mem (n : ℕ) (i : Fin m) (t : I) :
    (↑(approach n i t) : OnePoint (Space n)) ∈ outside n m := by
  by_cases ht : t = 1
  · rw [ht,approach_one]
    exact (foot n i).property
  apply mem_outside.mpr
  intro j _
  rw [approach_norm]
  have h : t.val < 1 := lt_of_le_of_ne t.property.2 (fun e => ht (Subtype.ext e))
  linarith

def whisker (n : ℕ) (i : Fin m) : Path (home n m) (foot n i) where
  toFun t := ⟨↑(approach n i t),approach_mem n i t⟩
  continuous_toFun := by
    have h : Continuous (approach n i) := by
      unfold approach
      fun_prop
    exact (OnePoint.continuous_coe.comp h).subtype_mk _
  source' := Subtype.ext (by simp [approach,home])
  target' := Subtype.ext (by simp [foot])

theorem collapse_whisker (n : ℕ) (i : Fin m) (t : I) :
    collapse n m (whisker n i t) = Wedge.base () (Fin m) () := by
  apply collapse_outer (approach_mem n i t)
  rw [approach_norm]
  linarith [t.property.2]

open Real

def circuit (n : ℕ) (i : Fin m) : Path (foot n i) (foot n i) where
  toFun t := ⟨↑(tube n i (0,cos (phase t),sin (phase t))),
    (tube_outside _ _ _ _).mpr (turn_ne_zero _)⟩
  continuous_toFun := by
    have h := (continuous_const (y := (0 : E n))).prodMk
      ((Real.continuous_cos.comp phase_continuous).prodMk
        (Real.continuous_sin.comp phase_continuous))
    exact (OnePoint.continuous_coe.comp ((tube_embedding n i).continuous.comp h)).subtype_mk _
  source' := Subtype.ext (by simp [foot])
  target' := Subtype.ext (by simp [foot])

theorem collapse_circuit (n : ℕ) (i : Fin m) (t : I) :
    collapse n m (circuit n i t) = roseLoop i (travel t) := by
  have he := collapse_near (p := tube n i (0,cos (phase t),sin (phase t)))
    (circuit n i t).property i (tube_near _ _ _ _)
  rw [tube_fst,tube_norm,sub_right_comm,sub_self,zero_sub,sub_sub_cancel] at he
  exact he.trans (congrArg (Wedge.loop () i) (travel_turn t))

end Brunnian.Pinch
