import SurfaceConcordance.GraphSixColumns

/-! Open intervals between the moving levels in the connecting annulus.
The last interval ends at the first moving level plus one, also for d = 1. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ}
def rear (d i : ℕ) (y : ℝ) : ℝ :=
  if i+1 < d then realLift d (i+1) y else realLift d 0 y + 1

theorem one_period (i : Fin d) (y : ℝ) :
    realLift d i y ∈ Ico (realLift d 0 y) (realLift d 0 y+1) := by
  rcases i with ⟨j,hj⟩
  rcases Nat.eq_zero_or_pos j with rfl|h
  · exact ⟨le_rfl,by dsimp; linarith⟩
  · exact ⟨(ordered h hj y).1.le,(ordered h hj y).2⟩

theorem rear_gt (i : Fin d) (y : ℝ) : realLift d i y < rear d i y := by
  unfold rear
  split
  · exact (ordered (Nat.lt_succ_self _) (by assumption) y).1
  · exact (one_period i y).2

theorem gap_avoids (i : Fin d) {y : I} {r : ℝ}
    (h : r ∈ Ioo (realLift d i y) (rear d i y)) (j : Fin d) :
    ang r ≠ value d j y := by
  have hr : r ∈ Ico (realLift d 0 y) (realLift d 0 y+1) := by
    refine ⟨(one_period i y).1.trans h.1.le,h.2.trans_le ?_⟩
    unfold rear
    split
    · exact (one_period ⟨i.val+1,by assumption⟩ y (d:=d)).2.le
    · exact le_rfl
  intro eq
  have k := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=1) hr (one_period j y)).mp eq
  rw [k] at h
  rcases lt_trichotomy j.val i.val with e|e|e
  · exact (ordered e i.isLt y).1.asymm h.1
  · rw [e] at h
    exact lt_irrefl _ h.1
  · have l := h.2
    rw [rear,ite_eq_left (show i.val+1 < d by omega)] at l
    rcases (show i.val+1 ≤ j.val by omega).eq_or_lt with q|q
    · rw [q] at l
      exact lt_irrefl _ l
    · exact (ordered q j.isLt y).1.asymm l

theorem in_some_gap (hd : 0 < d) (y : I) (u : Cycle)
    (away : ∀ i : Fin d, u ≠ value d i y) :
    ∃ (i : Fin d) (r : ℝ), r ∈ Ioo (realLift d i y) (rear d i y) ∧ ang r = u := by
  let r := AddCircle.equivIco (1:ℝ) (realLift d 0 y) u
  have hu : ang r.val = u := AddCircle.coe_equivIco
  have ne (i : Fin d) : r.val ≠ realLift d i y :=
    fun e => away i (hu.symm.trans (congrArg ang e))
  let P (i : ℕ) := realLift d i y < r.val
  have h0 : P 0 := lt_of_le_of_ne r.property.1 (Ne.symm (ne ⟨0,hd⟩))
  let k := Nat.findGreatest P (d-1)
  have hk : k ≤ d-1 := Nat.findGreatest_le _
  have small : P k := Nat.findGreatest_spec (P:=P) (Nat.zero_le (d-1)) h0
  refine ⟨⟨k,by omega⟩,r.val,⟨small,?_⟩,hu⟩
  change r.val < rear d k y
  unfold rear
  split
  next h =>
    refine lt_of_le_of_ne (le_of_not_gt ?_) (ne ⟨k+1,h⟩)
    intro l
    have : k+1 ≤ k := Nat.le_findGreatest (P:=P) (show k+1 ≤ d-1 by omega) l
    omega
  · exact r.property.2

def gap (i : Fin d) : Set N :=
  {z | ∃ (a : Ann) (r : ℝ), r ∈ Ioo (realLift d i a.1) (rear d i a.1) ∧ column (a,ang r) = z}

theorem gap_free (i : Fin d) : gap i ⊆ (sheets d)ᶜ := by
  rintro _ ⟨a,r,hr,rfl⟩ h
  obtain ⟨j,hj⟩ := (column_mem (Nat.zero_lt_of_lt i.isLt) a (ang r)).mp h
  exact gap_avoids i hr j hj

theorem column_in_gap (hd : 0 < d) (a : Ann) (u : Cycle) (h : column (a,u) ∉ sheets d) :
    ∃ i : Fin d, column (a,u) ∈ gap i := by
  obtain ⟨i,r,k,e⟩ := in_some_gap hd a.1 u
    (fun i e => h ((column_mem hd a u).mpr ⟨i,e⟩))
  exact ⟨i,a,r,k,by rw [e]⟩

theorem gap_connected (i : Fin d) : IsPathConnected (gap i) := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected (nonempty_Icc.mpr zero_le_one))
  have cr : Continuous (rear d i) := by
    unfold rear
    by_cases h : i.val+1 < d
    · simp only [h,↓reduceIte]; exact (realLift_smooth _ _).continuous
    · simp only [h,↓reduceIte]; exact (realLift_smooth _ _).continuous.add continuous_const
  let p (a : Ann) := realLift d i a.1
  let q (a : Ann) := rear d i a.1
  have cp : Continuous p := (realLift_smooth d i).continuous.comp
    (continuous_subtype_val.comp continuous_fst)
  have cq : Continuous q := cr.comp (continuous_subtype_val.comp continuous_fst)
  let mix (z : Ann × ℝ) := p z.1 + (q z.1-p z.1)*z.2
  let F (z : Ann × ℝ) := column (z.1,ang (mix z))
  have c : Continuous F := column.continuous.comp
    (continuous_fst.prodMk (ang.continuous.comp (show Continuous mix from by unfold mix; fun_prop)))
  have e : gap i = F '' (univ ×ˢ Ioo (0:ℝ) 1) := by
    ext z
    constructor
    · rintro ⟨a,r,h,rfl⟩
      have pos : 0 < q a - p a := sub_pos.mpr (rear_gt i a.1)
      refine ⟨(a,(r-p a)/(q a-p a)),⟨mem_univ _,div_pos (sub_pos.mpr h.1) pos,
        (div_lt_one pos).mpr (sub_lt_sub_right h.2 _)⟩,?_⟩
      change column (a,ang (p a + (q a-p a)*((r-p a)/(q a-p a)))) = _
      rw [mul_div_cancel₀ _ pos.ne',add_sub_cancel]
    · rintro ⟨⟨a,t⟩,⟨_,ht⟩,rfl⟩
      have pos : 0 < q a - p a := sub_pos.mpr (rear_gt i a.1)
      refine ⟨a,mix (a,t),?_,rfl⟩
      change p a < p a + (q a-p a)*t ∧ p a + (q a-p a)*t < q a
      exact ⟨lt_add_of_pos_right _ (mul_pos pos ht.1),
        by linarith [mul_lt_of_lt_one_right pos ht.2]⟩
  rw [e]
  exact (isPathConnected_univ.prod ((convex_Ioo (0:ℝ) 1).isPathConnected
    (nonempty_Ioo.mpr zero_lt_one))).image c

end SurfaceConcordance.GraphBuild.Cyclic
