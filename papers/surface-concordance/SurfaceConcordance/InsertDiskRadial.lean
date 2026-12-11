import SurfaceConcordance.InsertDiskChart
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! An explicit radial quotient which collapses the closed unit ball
and is the identity off the open ball of radius two. -/
noncomputable section
namespace SurfaceConcordance.Sphere.Disk
open Metric Set Topology Geometric
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def scale (r : ℝ) := min 1 (2 - 2 / max r 1)
def crush (v : E) := (scale ‖v‖) • v

theorem continuous_crush : Continuous (crush : E → E) := by
  unfold crush scale
  have pos (v : E) : max ‖v‖ 1 ≠ 0 := ne_of_gt (by positivity)
  exact (continuous_const.min (continuous_const.sub (continuous_const.div
    (continuous_norm.max continuous_const) pos))).smul continuous_id

theorem crush_fix (v : E) (h : 2 ≤ ‖v‖) : crush v = v := by
  have hp : 0 < ‖v‖ := by linarith
  have hl : 2/‖v‖ ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  unfold crush scale
  rw [max_eq_left (show 1 ≤ ‖v‖ by linarith),min_eq_left (by linarith),one_smul]

theorem scale_pos {r : ℝ} (h : 1 < r) : 0 < scale r := by
  have a : 2/r < 2 := by rw [div_lt_iff₀ (by linarith : 0 < r)]; linarith
  rw [scale,max_eq_left h.le,lt_min_iff]
  constructor <;> linarith

theorem crush_zero (v : E) : crush v = 0 ↔ ‖v‖ ≤ 1 := by
  rcases le_or_gt ‖v‖ 1 with h|h
  · simp [crush,scale,h]
  · have n : v ≠ 0 := fun e => by simp [e] at h; linarith
    simp [crush,n,ne_of_gt (scale_pos h),not_le.mpr h]

theorem crush_norm {v : E} (h : 1 < ‖v‖) :
    ‖crush v‖ = min ‖v‖ (2 * ‖v‖ - 2) := by
  have hp : 0 < ‖v‖ := by linarith
  rw [crush,norm_smul,Real.norm_eq_abs,abs_of_pos (scale_pos h),scale,max_eq_left h.le,
    min_mul_of_nonneg _ _ hp.le,one_mul,sub_mul,div_mul_cancel₀ _ hp.ne']

theorem crush_inj {u v : E} (hu : 1 < ‖u‖) (hv : 1 < ‖v‖)
    (eq : crush u = crush v) : u = v := by
  have e := congrArg norm eq
  rw [crush_norm hu,crush_norm hv] at e
  have n : ‖u‖ = ‖v‖ := by
    simp only [min_def] at e
    split_ifs at e <;> linarith
  unfold crush at eq
  rw [n] at eq
  have q := congrArg (fun z : E => (scale ‖v‖)⁻¹ • z) eq
  simpa only [inv_smul_smul₀ (scale_pos hv).ne'] using q

variable {M : Type*} [TopologicalSpace M] [T2Space M]
    (j : OpenPartialHomeomorph (Euc 3) M) (src : j.source = univ)

include src in
theorem image_closedBall (r : ℝ) (hr : r ≠ 0) :
    closure (j '' ball 0 r) = j '' closedBall 0 r := by
  have hj : Continuous j := continuousOn_univ.mp (src ▸ j.continuousOn)
  refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall _ _).image hj).isClosed) ?_
  rw [← closure_ball _ hr]
  exact image_closure_subset_closure_image hj

include src in
theorem collapse_exists :
    ∃ d : C(M,M), (∀ z ∉ j.target, d z = z) ∧ MapsTo d j.target j.target ∧
    (∀ z, d z = j 0 ↔ z ∈ closure (j '' ball 0 1)) ∧ InjOn d (closure (j '' ball 0 1))ᶜ := by
  have hj : Continuous j := continuousOn_univ.mp (src ▸ j.continuousOn)
  have hs (v : Euc 3) : v ∈ j.source := by rw [src]; trivial
  have hi : Function.Injective j := fun _ _ eq => j.injOn (hs _) (hs _) eq
  have hm (r : ℝ) : j '' closedBall 0 r ⊆ j.target := by
    rintro _ ⟨v,_,rfl⟩; exact j.map_source (hs v)
  let d (z : M) := if z ∈ j.target then j (crush (j.symm z)) else z
  have d_j (v : Euc 3) : d (j v) = j (crush v) := by
    simp only [d,ite_eq_left (j.map_source (hs v)),j.left_inv (hs v)]
  have fix (z : M) (h : z ∉ j '' ball 0 2) : d z = z := by
    by_cases hz : z ∈ j.target
    · have ne : 2 ≤ ‖j.symm z‖ := le_of_not_gt (fun a =>
        h ⟨j.symm z,mem_ball_zero_iff.mpr a,j.right_inv hz⟩)
      simp only [d,ite_eq_left hz,crush_fix _ ne,j.right_inv hz]
    exact ite_eq_right hz
  have dc : Continuous d := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ j.target
    · apply (hj.continuousAt.comp (continuous_crush.continuousAt.comp (j.continuousAt_symm hz))).congr
      filter_upwards [j.open_target.mem_nhds hz] with y hy
      exact (show d y = _ from ite_eq_left hy).symm
    · have h : z ∉ closure (j '' ball 0 2) := by
        rw [image_closedBall j src _ (by norm_num)]
        exact fun a => hz (hm _ a)
      apply continuousAt_id.congr
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
      exact (fix y fun a => hy (subset_closure a)).symm
  have outside (z : M) (hz : z ∉ j.target) : d z = z := ite_eq_right hz
  have maps : MapsTo d j.target j.target := by
    intro z hz
    rw [show d z = _ from ite_eq_left hz]
    exact j.map_source (hs _)
  refine ⟨⟨d,dc⟩,outside,maps,?_,?_⟩
  · intro z
    change d z = j 0 ↔ _
    rw [image_closedBall j src _ one_ne_zero]
    by_cases hz : z ∈ j.target
    · rw [← j.right_inv hz,d_j,hi.eq_iff,crush_zero]
      exact ⟨fun a => ⟨_,mem_closedBall_zero_iff.mpr a,rfl⟩,by
        rintro ⟨v,hv,he⟩; rw [← hi he]; exact mem_closedBall_zero_iff.mp hv⟩
    · rw [outside z hz]
      exact iff_of_false (fun e => hz (e.symm ▸ j.map_source (hs _))) (fun a => hz (hm _ a))
  · rw [image_closedBall j src _ one_ne_zero]
    intro u hu v hv
    change d u = d v → u = v
    have big (x : M) (hx : x ∈ j.target) (n : x ∉ j '' closedBall 0 1) : 1 < ‖j.symm x‖ :=
      lt_of_not_ge fun a => n ⟨_,mem_closedBall_zero_iff.mpr a,j.right_inv hx⟩
    intro eq
    by_cases a : u ∈ j.target <;> by_cases b : v ∈ j.target
    · have e : crush (j.symm u) = crush (j.symm v) := by
        apply hi
        rwa [← d_j,← d_j,j.right_inv a,j.right_inv b]
      exact j.symm.injOn a b (crush_inj (big _ a hu) (big _ b hv) e)
    · exact (b (outside v b ▸ eq ▸ maps a)).elim
    · exact (a (outside u a ▸ eq.symm ▸ maps b)).elim
    · rwa [outside _ a,outside _ b] at eq

end SurfaceConcordance.Sphere.Disk
