import SurfaceConcordance.GenericTracks
import SurfaceConcordance.ConcatSeam
import Mathlib.Geometry.Manifold.Instances.Icc

/-! Smoothness for the actual piecewise formula of collared track concatenation. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Set Filter Topology Concat
open scoped Manifold ContDiff

theorem smooth_low : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ low := by
  refine contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨low_cont,?_⟩
  have h : ContDiff ℝ ∞ (fun t : ℝ => t / 2) := by fun_prop
  exact h.contMDiff.comp contMDiff_subtypeVal_Icc

theorem smooth_high : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ high := by
  refine contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨high_cont,?_⟩
  have h : ContDiff ℝ ∞ (fun t : ℝ => (t+1) / 2) := by fun_prop
  exact h.contMDiff.comp contMDiff_subtypeVal_Icc

theorem smooth_flip : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ unitInterval.symm := by
  refine contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨unitInterval.continuous_symm,?_⟩
  have h : ContDiff ℝ ∞ (fun t : ℝ => 1 - t) := by fun_prop
  exact h.contMDiff.comp contMDiff_subtypeVal_Icc

theorem smooth_unlow {t : I} (h : t < mid) : ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ unlow t := by
  have a : ContDiff ℝ ∞ (fun s : ℝ => 2 * s) := by fun_prop
  have b : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞ (fun s : I => 2 * (s : ℝ)) :=
    a.contMDiff.comp contMDiff_subtypeVal_Icc
  have m : MapsTo (fun s : I => 2 * (s : ℝ)) (Iio mid) (Icc (0:ℝ) 1) := by
    intro s hs
    change (s : ℝ) < 1/2 at hs
    constructor <;> dsimp <;> linarith [s.property.1]
  exact (contMDiffOn_projIcc.comp b.contMDiffOn m).contMDiffAt (Iio_mem_nhds h)

theorem smooth_unhigh {t : I} (h : mid < t) : ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ unhigh t := by
  have a : ContDiff ℝ ∞ (fun s : ℝ => 2 * s - 1) := by fun_prop
  have b : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞ (fun s : I => 2 * (s : ℝ) - 1) :=
    a.contMDiff.comp contMDiff_subtypeVal_Icc
  have m : MapsTo (fun s : I => 2 * (s : ℝ) - 1) (Ioi mid) (Icc (0:ℝ) 1) := by
    intro s hs
    change (1:ℝ)/2 < (s : ℝ) at hs
    constructor <;> dsimp <;> linarith [s.property.2]
  exact (contMDiffOn_projIcc.comp b.contMDiffOn m).contMDiffAt (Ioi_mem_nhds h)

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Euc n) Y]
theorem smooth_time {k : I → I} (h : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ k) :
    ContMDiff (cyl n) (cyl n) ∞ (timeMap (P:=Y) k) :=
  contMDiff_fst.prodMk (h.comp contMDiff_snd)

theorem smooth_time_at {k : I → I} {z : Y × I} (h : ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ k z.2) :
    ContMDiffAt (cyl n) (cyl n) ∞ (timeMap k) z :=
  contMDiff_fst.contMDiffAt.prodMk (h.comp z contMDiff_snd.contMDiffAt)

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    {f g h : C(S,X)} {A : Track f g} {B : Track g h}

theorem smooth_terminal (ha : Generic A) : ContMDiff (𝓡 2) (𝓡 4) ∞ g := by
  have e : (fun u : S => (A.map (u,1)).1) = g := by
    funext u
    rw [A.top.self_of_nhds u]
  rw [← e]
  exact contMDiff_fst.comp
    (ha.1.comp (contMDiff_id.prodMk (contMDiff_const (c:=(1:I)))))

omit [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] in
theorem concat_seam_eventually (A : Track f g) (B : Track g h) :
    ∀ᶠ t in 𝓝 mid, ∀ z, concatMap A B (z,t) = (g z,t) := by
  have el : unlow mid = 1 := unlow_low 1
  have eu : unhigh mid = 0 := by rw [show mid = high 0 from join_eq,unhigh_high]
  have l : Tendsto unlow (𝓝 mid) (𝓝 1) := by
    simpa only [el] using (unlow_cont.continuousAt (x:=mid)).tendsto
  have u : Tendsto unhigh (𝓝 mid) (𝓝 0) := by
    simpa only [eu] using (unhigh_cont.continuousAt (x:=mid)).tendsto
  filter_upwards [l.eventually A.top,u.eventually B.bottom] with t hl hu
  intro z
  rcases le_total t mid with ht|ht
  · rw [map_on_low _ _ _ ht]
    change timeMap low (A.map (z,unlow t)) = _
    rw [hl]
    exact Prod.ext rfl (low_unlow ht)
  · rw [map_on_high _ _ _ ht]
    change timeMap high (B.map (z,unhigh t)) = _
    rw [hu]
    exact Prod.ext rfl (high_unhigh ht)

theorem smooth_concat (ha : Generic A) (hb : Generic B) :
    ContMDiff (cyl 2) (cyl 4) ∞ (concat A B).map := by
  intro z
  rcases lt_trichotomy z.2 mid with lt|eq|gt
  · have a : ContMDiffAt (cyl 2) (cyl 2) ∞ (timeMap unlow) z := smooth_time_at (smooth_unlow lt)
    have b : ContMDiff (cyl 2) (cyl 4) ∞ (timeMap low ∘ A.map) := (smooth_time smooth_low).comp ha.1
    apply (b.contMDiffAt.comp z a).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.continuousAt (x:=z)).eventually (gt_mem_nhds lt)]
      with w hw using map_on_low A B w (le_of_lt hw)
  · have e : ∀ᶠ t in 𝓝 z.2, ∀ s, concatMap A B (s,t) = (g s,t) := by
      rw [eq]; exact concat_seam_eventually A B
    apply (((smooth_terminal ha).comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(continuous_snd.continuousAt (x:=z)).eventually e] with w hw using hw _
  · have a : ContMDiffAt (cyl 2) (cyl 2) ∞ (timeMap unhigh) z := smooth_time_at (smooth_unhigh gt)
    have b : ContMDiff (cyl 2) (cyl 4) ∞ (timeMap high ∘ B.map) := (smooth_time smooth_high).comp hb.1
    apply (b.contMDiffAt.comp z a).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.continuousAt (x:=z)).eventually (lt_mem_nhds gt)]
      with w hw using map_on_high A B w (le_of_lt hw)

end SurfaceConcordance.Geometric
