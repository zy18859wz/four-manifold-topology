import SurfaceConcordance.SevenExterior
import SurfaceConcordance.BandCutoff
import SurfaceConcordance.MoveSmooth

/-! The smooth connecting annulus. The auxiliary normal coordinate
lets us recover the radius smoothly, including on either flat collar. -/
noncomputable section
namespace SurfaceConcordance.Handle
open Set Topology Manifold Filter Geometric
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev V := Euc 2
abbrev Box := V × ℝ × ℝ
def block : Set Box := {p | ‖p.1‖ ≤ 3 ∧ p.2.1 ∈ Icc 0 1 ∧ |p.2.2| ≤ 3}

def ht (x : V) := Band.cutoff ‖x‖
def factor (x : V) := (1-ht x) + ht x / ‖x‖^2
def invPt (x : V) := (‖x‖^2)⁻¹ • x
def neck (x : V) : Box :=
  (factor x • x,ht x,ht x * (1-ht x) * (‖x‖ - ‖x‖⁻¹))

theorem ht_range (x : V) : ht x ∈ Icc 0 1 := Band.cutoff_range _
theorem ht_inner {x : V} (h : ‖x‖ ≤ 1) : ht x = 1 :=
  Band.cutoff_flat _ ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (norm_nonneg _),h⟩
theorem ht_outer {x : V} (h : 2 ≤ ‖x‖) : ht x = 0 :=
  Band.cutoff_supported (by rw [abs_of_nonneg (norm_nonneg _)]; exact h)

theorem neck_in {x : V} (h : ht x = 1) : neck x = (invPt x,1,0) := by
  simp [neck,factor,h,invPt,one_div]

theorem neck_out {x : V} (h : ht x = 0) : neck x = (x,0,0) := by
  simp [neck,factor,h]

theorem factor_pos {x : V} (hx : x ≠ 0) : 0 < factor x := by
  have hr := norm_pos_iff.mpr hx
  obtain ⟨a,b⟩ := ht_range x
  rcases a.eq_or_lt with h|h
  · simp [factor,← h]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr b) (div_pos h (by positivity))

theorem neck_norm {x : V} (hx : x ≠ 0) :
    ‖(neck x).1‖ = (1 - ht x) * ‖x‖ + ht x * ‖x‖⁻¹ := by
  have hn := (norm_pos_iff.mpr hx).ne'
  change ‖factor x • x‖ = _
  rw [norm_smul,Real.norm_of_nonneg (factor_pos hx).le]
  unfold factor
  field_simp
  <;> ring

theorem neck_block {x : V} (h : 1/2 ≤ ‖x‖) (k : ‖x‖ ≤ 3) : neck x ∈ block := by
  have hr : 0 < ‖x‖ := by linarith
  have hi : ‖x‖⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hr).mpr (by linarith)
  obtain ⟨a,b⟩ := ht_range x
  have p : 0 ≤ 1-ht x := by linarith
  refine ⟨?_,ht_range x,?_⟩
  · rw [neck_norm (norm_pos_iff.mp hr)]
    nlinarith [mul_le_mul_of_nonneg_left k p,mul_le_mul_of_nonneg_left hi a]
  · change |ht x * (1-ht x) * (‖x‖ - ‖x‖⁻¹)| ≤ 3
    rw [abs_mul,abs_of_nonneg (mul_nonneg a p)]
    have ab : |‖x‖ - ‖x‖⁻¹| ≤ 3 :=
      abs_le.mpr ⟨by linarith,by linarith [inv_pos.mpr hr]⟩
    exact (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [sq_nonneg (ht x)])).trans ab

theorem neck_smooth {x : V} (hx : x ≠ 0) : ContDiffAt ℝ ∞ neck x := by
  have hr := (norm_pos_iff.mpr hx).ne'
  have hn : ContDiffAt ℝ ∞ (fun v : V => ‖v‖) x := contDiffAt_id.norm ℝ hx
  have hh : ContDiffAt ℝ ∞ ht x := Band.cutoff_smooth.contDiffAt.comp x hn
  unfold neck factor
  fun_prop (disch := first | exact hr | exact pow_ne_zero _ hr | exact hx)

def readLow (p : Box) : V := ((‖p.1‖ + p.2.2 / (1-p.2.1)) / ‖p.1‖) • p.1
def readHigh (p : Box) : V := ((‖p.1‖ - p.2.2 / p.2.1)⁻¹ / ‖p.1‖) • p.1

theorem radial_high {x : V} (hx : x ≠ 0) (hh : ht x ≠ 0) :
    ‖(neck x).1‖ - (neck x).2.2 / (neck x).2.1 = ‖x‖⁻¹ := by
  rw [neck_norm hx]
  change _ - (ht x * (1-ht x) * (‖x‖ - ‖x‖⁻¹)) / ht x = _
  field_simp
  <;> ring

theorem radial_low {x : V} (hx : x ≠ 0) (hh : ht x ≠ 1) :
    ‖(neck x).1‖ + (neck x).2.2 / (1-(neck x).2.1) = ‖x‖ := by
  rw [neck_norm hx]
  change _ + (ht x * (1-ht x) * (‖x‖ - ‖x‖⁻¹)) / (1-ht x) = _
  have hn : 1 - ht x ≠ 0 := sub_ne_zero.mpr hh.symm
  field_simp
  <;> ring

theorem norm_scale {x : V} (hx : x ≠ 0) :
    (‖x‖ / ‖(neck x).1‖) • (neck x).1 = x := by
  have hr := (norm_pos_iff.mpr hx).ne'
  have hf := (factor_pos hx).ne'
  change (‖x‖ / ‖factor x • x‖) • factor x • x = x
  rw [norm_smul,Real.norm_of_nonneg (factor_pos hx).le,smul_smul]
  convert one_smul ℝ x using 2
  field_simp

theorem read_low {x : V} (hx : x ≠ 0) (hh : ht x ≠ 1) : readLow (neck x) = x := by
  unfold readLow
  rw [radial_low hx hh,norm_scale hx]

theorem read_high {x : V} (hx : x ≠ 0) (hh : ht x ≠ 0) : readHigh (neck x) = x := by
  unfold readHigh
  rw [radial_high hx hh,inv_inv,norm_scale hx]

theorem neck_injective {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (e : neck x = neck y) : x = y := by
  have h : ht x = ht y := congrArg (fun u : Box => u.2.1) e
  by_cases i : ht x = 1
  · have hi : ht x ≠ 0 := by simp [i]
    exact (read_high hx hi).symm.trans ((congrArg readHigh e).trans (read_high hy (h ▸ hi)))
  exact (read_low hx i).symm.trans ((congrArg readLow e).trans (read_low hy (h ▸ i)))

theorem neck_leftInverse {x : V} (hx : x ≠ 0) :
    ∃ g : Box → V,ContDiffAt ℝ ∞ g (neck x) ∧ g ∘ neck =ᶠ[𝓝 x] id := by
  have hn : (neck x).1 ≠ 0 := smul_ne_zero (factor_pos hx).ne' hx
  have hp := (norm_pos_iff.mpr hn).ne'
  have smoothNorm : ContDiffAt ℝ ∞ (fun p : Box => ‖p.1‖) (neck x) :=
    contDiff_fst.contDiffAt.norm ℝ hn
  have hh : ContinuousAt ht x := Band.cutoff_smooth.continuous.continuousAt.comp continuous_norm.continuousAt
  by_cases i : ht x = 1
  · have hi : (neck x).2.1 ≠ 0 := by change ht x ≠ 0; simp [i]
    have hk := (radial_high hx hi).trans_ne (inv_ne_zero (norm_pos_iff.mpr hx).ne')
    refine ⟨readHigh,?_,?_⟩
    · unfold readHigh
      fun_prop (disch := first | exact hi | exact hn | exact hk | exact hp)
    filter_upwards [eventually_ne_nhds hx,hh.eventually (eventually_ne_nhds hi)] with y hy h
    exact read_high hy h
  have hi : 1 - (neck x).2.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm i)
  refine ⟨readLow,?_,?_⟩
  · unfold readLow
    fun_prop (disch := first | exact hi | exact hn | exact hp)
  filter_upwards [eventually_ne_nhds hx,hh.eventually (eventually_ne_nhds i)] with y hy h
  exact read_low hy h

end SurfaceConcordance.Handle
