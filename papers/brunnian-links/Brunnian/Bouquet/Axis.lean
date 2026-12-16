module

public import Brunnian.Bouquet.Interval
public import Brunnian.Bouquet.Pieces
public import Brunnian.Bouquet.Height

/-!
# Continuous arcs in the compactified axis
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Topology Filter
open scoped unitInterval OnePoint

variable {n m : ℕ} {i j : Fin m} {s t : I}

def axis (n : ℕ) (i : Fin m) (t : I) : OnePoint (Space n) :=
  if speed i (phase t) < 1 then ↑((extend i (phase t),0) : Space n) else ∞

theorem axis_finite (n : ℕ) (h : speed i (phase t) < 1) :
    axis n i t = ↑((extend i (phase t),0) : Space n) :=
  ite_eq_left h

theorem axis_open (n : ℕ) (i : Fin m) (a : t ≠ 0) (b : t ≠ 1) :
    axis n i t = ↑((extend i (phase t),0) : Space n) :=
  axis_finite n ((speed_le i _).trans_lt (phase_open a b))

theorem axis_escape {R : ℝ} {K : Set (Space n)} (hK : ∀ q ∈ K, height i q ≤ R)
    (h : R * (1 - speed i (phase t)) < |phase t|) :
    axis n i t ∈ OnePoint.some '' Kᶜ ∪ {∞} := by
  unfold axis
  split
  next s =>
    apply Or.inl
    refine ⟨_,fun e => ?_,rfl⟩
    have w := (max_le_iff.mp (hK (extend i (phase t),0) e)).1
    change |extend i (phase t) - center i| ≤ R at w
    rw [extend,add_sub_cancel_left,abs_div,abs_of_pos (sub_pos.mpr s)] at w
    exact h.not_ge ((div_le_iff₀ (sub_pos.mpr s)).mp w)
  next => exact Or.inr rfl

theorem axis_continuous (n : ℕ) (i : Fin m) : Continuous (axis n i) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hc := ((speed_continuous i).comp phase_continuous).continuousAt (x := t)
  by_cases h : speed i (phase t) < 1
  · have hd : ContinuousAt (fun u => extend i (phase u)) t :=
      continuousAt_const.add (phase_continuous.continuousAt.div
        (continuousAt_const.sub hc) (sub_pos.mpr h).ne')
    have he : ContinuousAt (fun u => (↑((extend i (phase u),0) : Space n) : OnePoint (Space n))) t :=
      OnePoint.continuous_coe.continuousAt.comp (hd.prodMk continuousAt_const)
    apply he.congr
    filter_upwards [hc.eventually (gt_mem_nhds h)] with u hu
    exact (axis_finite n (i := i) (t := u) hu).symm
  · have e := le_antisymm ((speed_le i _).trans (phase_bound t)) (le_of_not_gt h)
    unfold ContinuousAt
    rw [axis,ite_eq_right h]
    apply OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr
    rintro K ⟨_,hk⟩
    obtain ⟨R,_,hK⟩ := height_bound i hk
    have hl : ContinuousAt (fun u => R * (1 - speed i (phase u))) t :=
      continuousAt_const.mul (continuousAt_const.sub hc)
    have hr : R * (1 - speed i (phase t)) < |phase t| := by
      rw [e,sub_self,mul_zero]
      linarith [speed_le i (phase t)]
    filter_upwards [hl.eventually_lt phase_continuous.abs.continuousAt hr] with u hu
    exact axis_escape hK hu

theorem axis_mem (n : ℕ) (i : Fin m) (t : I) : axis n i t ∈ skeleton n m := by
  unfold axis
  split
  · exact skeleton_some.mpr (.inl rfl)
  · trivial

def arc (n : ℕ) (i : Fin m) : C(I,↥(skeleton n m)) :=
  ⟨fun t => ⟨axis n i t,axis_mem n i t⟩,(axis_continuous n i).subtype_mk _⟩

@[simp] theorem arc_val (n : ℕ) (i : Fin m) (t : I) :
    (arc n i t).val = axis n i t := rfl

theorem arc_zero (n : ℕ) (i : Fin m) : (arc n i 0).val ∈ bars n m := by
  rw [arc_val,axis,phase_zero]
  split
  next h => exact bars_some.mpr (extend_left h)
  next => trivial

theorem arc_one (n : ℕ) (i : Fin m) : (arc n i 1).val ∈ bars n m := by
  rw [arc_val,axis,phase_one]
  split
  next h => exact bars_some.mpr (extend_right h)
  next => trivial

theorem arc_away (n : ℕ) (i : Fin m) (a : t ≠ 0) (b : t ≠ 1) :
    (arc n i t).val ∉ bars n m := by
  rw [arc_val,axis_open _ _ a b,bars_some]
  exact (extend_interior (phase_open a b)).2

end Brunnian.Bouquet
