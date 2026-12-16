module

public import Brunnian.Relative.Hemispheres

/-!
# Enlarging the lower hemisphere without meeting the axis

An explicit family of smooth balls up to a positive latitude. The formulas
are nonsingular at the south pole and up to the edge of the larger ball.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits Stereo
open scoped ContDiff

def lowerBall (a : ℝ) : Region := {x ∈ sphere 4 | x 2 ≤ a}
def factor (a : ℝ) (x : V) := √((1+a) * (2 - (1+a)*r x))
def below (a : ℝ) (x : V) := pt (factor a x * x 0) (factor a x * x 1)
  ((1+a)*r x - 1) (factor a x * x 2) (factor a x * x 3)
def invFactor (a : ℝ) (y : V) := √((1+a) * (1-y 2))
def above (a : ℝ) (y : V) := pt (y 0 / invFactor a y) (y 1 / invFactor a y) (y 3 / invFactor a y)
  (y 4 / invFactor a y) 0

variable {a : ℝ} (ha : 0 < a) (ha' : a < 1) {x y : V}

include ha ha' in
theorem factor_pos (hx : x ∈ disk 4) : 0 < (1+a) * (2 - (1+a)*r x) := by
  apply mul_pos (by linarith)
  have hr : r x ≤ 1 := hx.2
  nlinarith

include ha ha' in
theorem invFactor_pos (hy : y ∈ lowerBall a) : 0 < (1+a) * (1-y 2) :=
  mul_pos (by linarith) (by linarith [hy.2])

include ha ha' in
theorem below_maps : MapsTo (below a) (disk 4) (lowerBall a) := by
  intro x hx
  refine ⟨⟨pt_plane _ _ _ _ _, ?_⟩, ?_⟩
  · change squareSum 0 5 (below a x) = _
    rw [below, sq5]
    calc
      _ = factor a x ^ 2 * r x + ((1+a)*r x - 1)^2 := by
        conv_rhs => lhs; rhs; rw [r, sq4]
        ring
      _ = 1 := by rw [factor, Real.sq_sqrt (factor_pos ha ha' hx).le]; ring
  · change (1+a)*r x - 1 ≤ a
    nlinarith [show r x ≤ 1 from hx.2]

include ha ha' in
theorem above_below (hx : x ∈ disk 4) : above a (below a x) = x := by
  have e : invFactor a (below a x) = factor a x := by
    change √((1+a)*(1-((1+a)*r x - 1))) = _
    rw [show 1-((1+a)*r x - 1) = 2-(1+a)*r x by ring]; rfl
  have hp : 0 < factor a x := Real.sqrt_pos.mpr (factor_pos ha ha' hx)
  rw [above, e]
  change pt (factor a x * x 0 / _) (factor a x * x 1 / _)
    (factor a x * x 2 / _) (factor a x * x 3 / _) 0 = _
  simp only [mul_div_cancel_left₀ _ hp.ne']
  exact unpack4 hx.1

include ha ha' in
theorem above_radius (hy : y ∈ lowerBall a) : r (above a y) = (1 + y 2) / (1+a) := by
  have he := Round.sum hy.1
  rw [Round.u, Round.v, squareSum02, squareSum25] at he
  have hq := invFactor_pos ha ha' hy
  have h : 0 < invFactor a y := Real.sqrt_pos.mpr hq
  have hp : 0 < 1 + a := by linarith
  have hs : invFactor a y ^ 2 = (1+a)*(1-y 2) := Real.sq_sqrt hq.le
  rw [r, sq4]
  change (y 0 / invFactor a y)^2 + (y 1 / invFactor a y)^2 +
    (y 3 / invFactor a y)^2 + (y 4 / invFactor a y)^2 = _
  field_simp
  rw [hs]
  nlinarith [congrArg (fun w => a * w) he]

include ha ha' in
theorem above_maps : MapsTo (above a) (lowerBall a) (disk 4) := by
  intro y hy
  refine ⟨pt_plane4 _ _ _ _, ?_⟩
  change r (above a y) ≤ 1
  rw [above_radius ha ha' hy]
  exact (div_le_one (by linarith : 0 < 1+a)).mpr (by linarith [hy.2])

include ha ha' in
theorem below_above (hy : y ∈ lowerBall a) : below a (above a y) = y := by
  have hp : 0 < invFactor a y := Real.sqrt_pos.mpr (invFactor_pos ha ha' hy)
  have ht : (1+a) * r (above a y) = 1+y 2 := by
    rw [above_radius ha ha' hy, mul_div_cancel₀ _ (by linarith : 1+a ≠ 0)]
  have he : factor a (above a y) = invFactor a y := by
    rw [factor, ht, show 2-(1+y 2) = 1-y 2 by ring]; rfl
  rw [below, he, ht, add_sub_cancel_left]
  change pt (invFactor a y * (y 0 / invFactor a y)) (invFactor a y * (y 1 / invFactor a y))
    (y 2) (invFactor a y * (y 3 / invFactor a y)) (invFactor a y * (y 4 / invFactor a y)) = _
  simp only [mul_div_cancel₀ _ hp.ne']
  exact unpack hy.1.1

include ha ha' in
theorem below_diff : IsDiff (below a) (disk 4) (lowerBall a) := by
  have hm := below_maps ha ha'
  refine ⟨⟨hm, ?_, above a, fun _ hx => above_below ha ha' hx, ?_⟩,
    fun y hy => ⟨_, above_maps ha ha' hy, below_above ha ha' hy⟩⟩
  · let U := {x | 0 < (1+a) * (2 - (1+a)*r x)}
    have hr : ContDiff ℝ ∞ r := smooth_sum 0 4
    have hc : ContDiff ℝ ∞ (fun x => (1+a) * (2 - (1+a)*r x)) := by fun_prop
    have hU : IsOpen U := isOpen_lt continuous_const hc.continuous
    have hf : ContDiffOn ℝ ∞ (factor a) U := hc.contDiffOn.sqrt fun x hx =>
      (show 0 < (1+a) * (2 - (1+a)*r x) from hx).ne'
    have hs : ContDiffOn ℝ ∞ (below a) U := by
      apply smooth_pt
      all_goals first | exact hf.mul (by fun_prop) | fun_prop
    exact fun x hx => ⟨_, hU, factor_pos ha ha' hx, _, hs, fun _ _ => rfl⟩
  · let U := {y : V | 0 < (1+a) * (1-y 2)}
    have hc : ContDiff ℝ ∞ (fun y : V => (1+a) * (1-y 2)) := by fun_prop
    have hU : IsOpen U := isOpen_lt continuous_const hc.continuous
    have hf : ContDiffOn ℝ ∞ (invFactor a) U := hc.contDiffOn.sqrt fun y hy =>
      (show 0 < (1+a) * (1-y 2) from hy).ne'
    have hn : ∀ y ∈ U, invFactor a y ≠ 0 := fun _ hy => (Real.sqrt_pos.mpr hy).ne'
    have hs : ContDiffOn ℝ ∞ (above a) U := by
      apply smooth_pt
      all_goals first | exact contDiffOn_const | exact ContDiffOn.div (by fun_prop) hf hn
    exact fun y hy => ⟨_, hU, invFactor_pos ha ha' (hm.image_subset hy), _, hs, fun _ _ => rfl⟩

theorem lower_buffer {C : Region} (hc : IsCompact C) (hs : C ⊆ sphere 4 \ minus) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ Disjoint (lowerBall a) C := by
  rcases C.eq_empty_or_nonempty with he | hn
  · exact ⟨1/2, by norm_num, by norm_num, by simp [he]⟩
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hn (continuous_apply (2 : Fin 10)).continuousOn
  have hp : 0 < x 2 := lt_of_not_ge fun h => (hs hx).2 (minus_iff.mpr ⟨(hs hx).1,h⟩)
  have hl : x 2 ≤ 1 := (abs_le.mp (disk_coord (sphere_disk_subset 4 (hs hx).1) 2)).2
  refine ⟨x 2 / 2, by positivity, by linarith, disjoint_left.mpr ?_⟩
  intro y hy hy'
  have hle : x 2 ≤ y 2 := hmin hy'
  linarith [hy.2]

theorem lower_open {a : ℝ} (ha : 0 < a) :
    ∃ U : Region, IsOpen U ∧ minus ⊆ U ∧ sphere 4 ∩ U ⊆ lowerBall a :=
  ⟨{x : V | x 2 < a}, isOpen_lt (continuous_apply _) continuous_const,
    fun _ hx => lt_of_le_of_lt (minus_iff.mp hx).2 ha, fun _ hx => ⟨hx.1, le_of_lt hx.2⟩⟩

end Brunnian.Relative

