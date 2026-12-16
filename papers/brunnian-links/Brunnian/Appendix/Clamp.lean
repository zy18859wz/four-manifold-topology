module

public import Brunnian.Appendix.NormalPlane

/-!
# Comparing nested charts without any smoothness hypothesis

A radial map supported outside a ball takes the whole punctured model
into that ball and is homotopic to the identity. Comparison in two
successively smaller neighborhoods supplies a right homotopy inverse
to the change of chart on punctured models.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Appendix
open Set Function Metric Topology

variable {n m : ℕ}
namespace Hollow

def ratio (r : ℝ) (x : Hollow n) : ℝ := r / max r ‖x.val‖

variable {r : ℝ} (hr : 0 < r)

include hr in
theorem ratio_pos (x : Hollow n) : 0 < ratio r x :=
  div_pos hr (lt_max_of_lt_left hr)

include hr in
theorem ratio_continuous : Continuous (ratio (n := n) r) := by
  unfold ratio
  exact continuous_const.div₀ (continuous_const.max continuous_subtype_val.norm)
    (fun _ => (lt_max_of_lt_left hr).ne')

def clamp (hr : 0 < r) : C(Hollow n,Hollow n) :=
  ⟨fun x => ⟨ratio r x • x.val, smul_ne_zero (ratio_pos hr x).ne' x.property⟩,
   ((ratio_continuous hr).smul continuous_subtype_val).subtype_mk _⟩

theorem clamp_mem (x : Hollow n) : (clamp hr x).val ∈ closedBall (0 : Model n) r := by
  rw [mem_closedBall,dist_zero_right]
  change ‖ratio r x • x.val‖ ≤ r
  rw [norm_smul,Real.norm_of_nonneg (ratio_pos hr x).le]
  exact (mul_le_mul_of_nonneg_left (le_max_right r ‖x.val‖) (ratio_pos hr x).le).trans_eq
    (div_mul_cancel₀ _ (lt_max_of_lt_left hr).ne')

theorem clamp_fixed (x : Hollow n) (hx : x.val ∈ closedBall (0 : Model n) r) :
    clamp hr x = x := by
  rw [mem_closedBall,dist_zero_right] at hx
  apply Subtype.ext
  change ratio r x • x.val = _
  rw [ratio,max_eq_left hx,div_self hr.ne',one_smul]

theorem clamp_homotopic : (clamp (n := n) hr).Homotopic (ContinuousMap.id _) := by
  let f (z : unitInterval × Hollow n) := (1-z.1.val) * ratio r z.2 + z.1.val
  have p (z : unitInterval × Hollow n) : 0 < f z := by
    have a := z.1.property
    rcases eq_or_lt_of_le a.1 with h|h
    · simp [f,← h,ratio_pos hr]
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr a.2) (ratio_pos hr _).le) h
  have u : Continuous f := by
    have q := (ratio_continuous (n := n) hr).comp (continuous_snd (X := unitInterval))
    exact ((continuous_const.sub continuous_fst.subtype_val).mul q).add
      continuous_fst.subtype_val
  refine ⟨⟨⟨fun z => ⟨f z • z.2.val,smul_ne_zero (p z).ne' z.2.property⟩,
    (u.smul continuous_snd.subtype_val).subtype_mk _⟩,?_,?_⟩⟩
  · intro x
    exact Subtype.ext (show f (0,x) • x.val = ratio r x • x.val by simp [f])
  · intro x
    exact Subtype.ext (show f (1,x) • x.val = x.val by simp [f])

end Hollow

end Brunnian.Appendix
