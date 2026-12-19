module

public import Mathlib

@[expose] public section
noncomputable section

/-! Dilation of a bounded-displacement homeomorphism extended by the identity
outside a cylinder. The real coordinate and the transverse coordinates are scaled
together. The argument uses no differentiability or periodicity. -/

namespace Dilation
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At zero this formula gives the identity, since its correction term vanishes. -/
def C (f : E → E) (t : ℝ) (z : E) : E :=
  z + t • (f (t⁻¹ • z) - t⁻¹ • z)

@[simp] theorem zero (f : E → E) (z : E) : C f 0 z = z := by simp [C]
@[simp] theorem one (f : E → E) (z : E) : C f 1 z = f z := by simp [C]

theorem formula (f : E → E) {t : ℝ} (ht : t ≠ 0) (z : E) :
    C f t z = t • f (t⁻¹ • z) := by
  rw [C, smul_sub, smul_inv_smul₀ ht]
  abel

theorem bound {f : E → E} {D : ℝ} (h : ∀ z, ‖f z - z‖ ≤ D) (t : ℝ) (z : E) :
    ‖C f t z - z‖ ≤ |t| * D := by
  rw [C, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

theorem joint {f : E → E} {D : ℝ} (hf : Continuous f) (h : ∀ z, ‖f z - z‖ ≤ D) :
    Continuous (fun p : ℝ × E => C f p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases ht : p.1 = 0
  · have hv : Tendsto (fun q : ℝ × E => |q.1| * D) (𝓝 p) (𝓝 0) := by
      have hc : Continuous (fun q : ℝ × E => |q.1| * D) := by fun_prop
      simpa [ht] using hc.tendsto p
    have he : Tendsto (fun q : ℝ × E => C f q.1 q.2 - q.2) (𝓝 p) (𝓝 0) :=
      squeeze_zero_norm (fun q => bound h q.1 q.2) hv
    unfold ContinuousAt
    simpa [ht] using he.add (continuous_snd.tendsto p)
  · have hv := (continuousAt_fst.inv₀ ht).smul (continuousAt_snd (p := p))
    exact continuousAt_snd.add (continuousAt_fst.smul ((hf.continuousAt.comp hv).sub hv))

theorem left {f g : E → E} (h : Function.LeftInverse g f) (t : ℝ) :
    Function.LeftInverse (C g t) (C f t) := by
  intro z
  by_cases ht : t = 0
  · simp [ht]
  rw [formula _ ht, formula _ ht, inv_smul_smul₀ ht, h, smul_inv_smul₀ ht]

theorem isotopy (f : E ≃ₜ E) {D : ℝ} (h : ∀ z, ‖f z - z‖ ≤ D) :
    Continuous (fun p : ℝ × E => C f p.1 p.2) ∧
    Continuous (fun p : ℝ × E => C f.symm p.1 p.2) ∧
    ∀ t : ℝ, Function.LeftInverse (C f.symm t) (C f t) ∧
      Function.RightInverse (C f.symm t) (C f t) := by
  have hi : ∀ z, ‖f.symm z - z‖ ≤ D := by
    intro z
    rw [norm_sub_rev]
    simpa using h (f.symm z)
  exact ⟨joint f.continuous h, joint f.symm.continuous hi,
    fun t => ⟨left f.left_inv t, left f.right_inv t⟩⟩

theorem exterior {f : ℝ × E → ℝ × E} (h : ∀ z : ℝ × E, 1 ≤ ‖z.2‖ → f z = z)
    (t : ℝ) (z : ℝ × E) (hz : |t| ≤ ‖z.2‖) : C f t z = z := by
  by_cases ht : t = 0
  · simp [ht]
  rw [formula _ ht, h, smul_inv_smul₀ ht]
  change 1 ≤ ‖t⁻¹ • z.2‖
  rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_eq_div, one_le_div (abs_pos.mpr ht)]
  exact hz

omit [NormedSpace ℝ E] in
/-- Deck equivariance on the strip and triviality outside it give the uniform
bound needed by 'isotopy'. The transverse closed ball is compact. -/
theorem slab_bound [ProperSpace E] (f : ℝ × E → ℝ × E) (hf : Continuous f)
    (hper : ∀ (x : ℝ) (v : E) (m : ℤ), f (x + m, v) = f (x, v) + ((m : ℝ), 0))
    (hext : ∀ z : ℝ × E, 1 ≤ ‖z.2‖ → f z = z) :
    ∃ D : ℝ, ∀ z, ‖f z - z‖ ≤ D := by
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : E) 1)
  obtain ⟨D, hD⟩ := hc.bddAbove_image (hf.sub continuous_id).norm.continuousOn
  refine ⟨max 0 D, ?_⟩
  rintro ⟨x, v⟩
  by_cases hv : 1 ≤ ‖v‖
  · rw [hext _ hv, sub_self, norm_zero]
    exact le_max_left _ _
  let y : ℝ := x - ⌊x⌋
  have hy : y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hm : v ∈ Metric.closedBall (0 : E) 1 := by
    simpa [Metric.mem_closedBall] using (le_of_not_ge hv)
  have hb : ‖f (y, v) - (y, v)‖ ≤ D := hD ⟨(y,v), ⟨hy, hm⟩, rfl⟩
  have eq : f (x, v) - (x, v) = f (y, v) - (y, v) := by
    have hx : (x, v) = (y, v) + ((⌊x⌋ : ℝ), (0 : E)) := by simp [y]
    have hd : f (x, v) = f (y, v) + ((⌊x⌋ : ℝ), (0 : E)) := by
      simpa only [y, sub_add_cancel] using hper y v ⌊x⌋
    rw [hd, hx, add_sub_add_right_eq_sub]
  rw [eq]
  exact hb.trans (le_max_right _ _)

end Dilation
