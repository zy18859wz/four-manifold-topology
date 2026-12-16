module

public import Brunnian.Bouquet.Height

/-!
# The deformation on the affine chart

The lifted map is continuous at points of the axis by the norm formula.
At a zero denominator away from the deleted sphere the height estimate
gives convergence to the point at infinity.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Topology Filter
open scoped OnePoint

variable {n m : ℕ} {i : Fin m} {p : Space n} {t : unitInterval}

theorem continuousAt_dilate {z : unitInterval × Space n} (hs : 0 < factor i z.1 z.2) :
    ContinuousAt (fun w : unitInterval × Space n => dilate i (factor i w.1 w.2) w.2) z := by
  have hf := (factor_continuous (n := n) i).continuousAt (x := z)
  have hu : ContinuousAt (fun w : unitInterval × Space n => w.2.2) z := by fun_prop
  have hr : ContinuousAt (fun w : unitInterval × Space n => radius (factor i w.1 w.2) w.2) z :=
    continuousAt_const.add ((hu.norm.sub continuousAt_const).div hf hs.ne')
  apply ContinuousAt.prodMk
  · exact continuousAt_const.add
      (((continuousAt_fst.comp continuousAt_snd).sub continuousAt_const).div hf hs.ne')
  · by_cases h : z.2.2 = 0
    · change Tendsto _ _ (𝓝 ((radius (factor i z.1 z.2) z.2 / ‖z.2.2‖) • z.2.2))
      rw [radius_zero h,zero_div,zero_smul,tendsto_zero_iff_norm_tendsto_zero]
      have hr' := hr.tendsto
      simp only [radius_zero h] at hr'
      apply hr'.congr'
      filter_upwards [hf.eventually (lt_mem_nhds hs)] with w hw
      exact (dilate_norm (i := i) (t := w.1) (p := w.2) hw).symm
    exact (hr.div hu.norm (norm_ne_zero_iff.mpr h)).smul hu

def atFinite (i : Fin m) (z : unitInterval × Space n) : OnePoint (Space n) :=
  if factor i z.1 z.2 = 0 then ∞ else ↑(dilate i (factor i z.1 z.2) z.2)

theorem atFinite_pos (hs : 0 < factor i t p) :
    atFinite i (t,p) = ↑(dilate i (factor i t p) p) :=
  ite_eq_right hs.ne'

theorem atFinite_zero (hs : factor i t p = 0) : atFinite i (t,p) = ∞ :=
  ite_eq_left hs

theorem atFinite_escape {R : ℝ} {K : Set (Space n)} (hR : ∀ q ∈ K, height i q ≤ R)
    (ha : R * factor i t p < height i p) :
    atFinite i (t,p) ∈ OnePoint.some '' Kᶜ ∪ {∞} := by
  rcases (factor_nonneg i t p).eq_or_lt with e|s
  · exact Or.inr (atFinite_zero e.symm)
  rw [atFinite_pos s]
  exact Or.inl ⟨_,fun h => ha.not_ge (height_input s (hR _ h)),rfl⟩

theorem continuousAt_atFinite (i : Fin m) (t : unitInterval)
    (ho : (p : OnePoint (Space n)) ∈ outside n m) :
    ContinuousAt (atFinite i) (t,p) := by
  have hf := (factor_continuous (n := n) i).continuousAt (x := (t,p))
  rcases (factor_nonneg i t p).eq_or_lt with e|s
  · unfold ContinuousAt
    rw [atFinite_zero e.symm]
    apply OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr
    rintro K ⟨_,hk⟩
    obtain ⟨R,_,hR⟩ := height_bound i hk
    have hd : ContinuousAt (fun w : unitInterval × Space n => height i w.2) (t,p) :=
      (height_continuous i).continuousAt.comp continuousAt_snd
    have hs : R * factor i t p < height i p := by rw [← e,mul_zero]; exact height_pos i ho
    filter_upwards [((continuousAt_const (y := R)).mul hf).eventually_lt hd hs] with w hw
    exact atFinite_escape hR hw
  · apply (OnePoint.continuous_coe.continuousAt.comp
      (continuousAt_dilate (z := (t,p)) s)).congr
    filter_upwards [hf.eventually (lt_mem_nhds s)] with w hw
    exact (atFinite_pos (i := i) (t := w.1) (p := w.2) hw).symm

end Brunnian.Bouquet
