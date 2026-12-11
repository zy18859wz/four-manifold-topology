import SurfaceConcordance.EightQiaoInput
import SurfaceConcordance.UniformCollars

/-! Smooth clamping in an arbitrarily small pair of product collars.
Only the spatial coordinates are precomposed with the clamp. -/
noncomputable section
namespace SurfaceConcordance.Qiao.Full
open Set Filter Topology Geometric
open scoped Manifold ContDiff
set_option maxHeartbeats 650000

def scale (a t : ℝ) : ℝ := Real.smoothTransition ((2*t - a)/a)
theorem scale_one {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) : scale a t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ ha).mpr (by linarith))
theorem scale_zero {a t : ℝ} (ha : 0 < a) (ht : t ≤ a/2) : scale a t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)
theorem scale_mem (a t : ℝ) : scale a t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

def clampReal (a c t : ℝ) : ℝ :=
  1 - (1 - t * scale a t) * scale (1-c) (1-t)

theorem clamp_mem (a c : ℝ) (t : I) : clampReal a c t ∈ Icc (0:ℝ) 1 := by
  have s := scale_mem a t
  have h := scale_mem (1-c) (1-t)
  have l := mul_nonneg t.property.1 s.1
  have u := mul_le_one₀ t.property.2 s.1 s.2
  exact ⟨sub_nonneg.mpr (mul_le_one₀ (sub_le_self _ l) h.1 h.2),
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr u) h.1)⟩

def clamp (a c : ℝ) : C(I,I) :=
  ⟨fun t => ⟨clampReal a c t,clamp_mem a c t⟩,by
    apply Continuous.subtype_mk
    unfold clampReal scale
    fun_prop⟩

theorem clamp_smooth (a c : ℝ) : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (clamp a c) := by
  have sm : ContDiff ℝ ∞ (clampReal a c) := by unfold clampReal scale; fun_prop
  exact contMDiff_iff_comp_subtypeVal_Icc.mpr
    ⟨(clamp a c).continuous,sm.contMDiff.comp contMDiff_subtypeVal_Icc⟩

theorem clamp_exists {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    {f g : C(S,Y)} (F : Track f g) :
    ∃ k : C(I,I), ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ k ∧
      (∀ᶠ t in 𝓝 (0:I), k t = 0) ∧ (∀ᶠ t in 𝓝 (1:I), k t = 1) ∧
      ∀ z t, (F.map (z,k t)).1 = (F.map (z,t)).1 := by
  obtain ⟨b,hb,hb'⟩ := exists_between (show (0 : I) < 1 from zero_lt_one)
  obtain ⟨a,ha,ha'⟩ := (nhds_bot_basis_Iic (α := I)).mem_iff.mp
    (inter_mem F.bottom (Iio_mem_nhds hb))
  obtain ⟨c,hc,hc'⟩ := (nhds_top_basis_Ici (α := I)).mem_iff.mp
    (inter_mem F.top (Ioi_mem_nhds hb'))
  have hac : a < c := lt_trans (ha' (show a ∈ Iic a by simp)).2
    (hc' (show c ∈ Ici c by simp)).2
  have pos : 0 < (a:ℝ) := ha
  have endpos : 0 < 1 - (c:ℝ) := sub_pos.mpr hc
  have ac : (a:ℝ) < c := hac
  let k := clamp a c
  have low (t : I) (h : (t:ℝ) ≤ c) : (k t:ℝ) = t * scale a t := by
    change clampReal a c t = _
    rw [clampReal,scale_one endpos (by linarith),mul_one,sub_sub_cancel]
  have high (t : I) (h : (a:ℝ) ≤ t) : (k t:ℝ) = 1-(1-t)*scale (1-c) (1-t) := by
    change clampReal a c t = _
    rw [clampReal,scale_one pos h,mul_one]
  refine ⟨k,clamp_smooth _ _,?_,?_,?_⟩
  · filter_upwards [continuous_subtype_val.continuousAt (x:=(0:I)) (Iio_mem_nhds
      (show ((0:I):ℝ) < a/2 by change (0:ℝ) < a/2; linarith))] with t ht
    change (t:ℝ) < a/2 at ht
    exact Subtype.ext ((low t (by linarith)).trans (by rw [scale_zero pos ht.le,mul_zero]; rfl))
  · filter_upwards [continuous_subtype_val.continuousAt (x:=(1:I)) (Ioi_mem_nhds
      (show 1-(1-(c:ℝ))/2 < ((1:I):ℝ) by change 1-(1-(c:ℝ))/2 < 1; linarith))] with t ht
    change 1-(1-(c:ℝ))/2 < t at ht
    exact Subtype.ext ((high t (by linarith)).trans (by rw [scale_zero endpos (by linarith), mul_zero,sub_zero]; rfl))
  · intro z t
    rcases le_total t a with l|l
    · have le : k t ≤ a := by
        change (k t:ℝ) ≤ a
        rw [low t (show (t:ℝ) ≤ (c:ℝ) from l.trans hac.le)]
        exact (mul_le_of_le_one_right t.property.1 (scale_mem _ _).2).trans l
      rw [(ha' le).1 z,(ha' l).1 z]
    rcases le_total c t with u|u
    · have le : c ≤ k t := by
        change (c:ℝ) ≤ k t
        rw [high t l]
        have r := mul_le_of_le_one_right (sub_nonneg.mpr t.property.2) (scale_mem (1-c) (1-t)).2
        linarith [show (c:ℝ) ≤ t from u]
      rw [(hc' le).1 z,(hc' u).1 z]
    have eq : k t = t := Subtype.ext ((low t u).trans (by rw [scale_one pos l,mul_one]))
    rw [eq]

end SurfaceConcordance.Qiao.Full
