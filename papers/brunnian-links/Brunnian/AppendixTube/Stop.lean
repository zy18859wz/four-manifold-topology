module

public import Brunnian.AppendixTube.Trim
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A global smooth function cutting a tube at radius r

Inside the half-radius solid the value is exactly r² − ‖w‖².
A bump function keeps the value strictly negative beyond it and
constant off the unit solid.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube
open Set Function Topology Filter Appendix Manifold
open scoped Manifold ContDiff

namespace Stop

def bump : ContDiffBump (0:ℂ) := ⟨1/2,1,by norm_num,by norm_num⟩

def localValue (r : ℝ) (w : ℂ) : ℝ := bump w * (1/4 - ‖w‖ ^ 2) - (1/4 - r^2)

theorem smooth (r : ℝ) : ContDiff ℝ ∞ (localValue r) :=
  (bump.contDiff.mul (contDiff_const.sub (contDiff_norm_sq ℝ))).sub contDiff_const

theorem near (r : ℝ) {w : ℂ} (h : ‖w‖ ≤ 1/2) : localValue r w = r^2 - ‖w‖^2 := by
  rw [localValue,bump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr h)]
  ring

theorem far (r : ℝ) {w : ℂ} (h : 1 ≤ ‖w‖) : localValue r w = -(1/4-r^2) := by
  have e : bump.rOut ≤ dist w 0 := by rw [dist_zero_right]; exact h
  rw [localValue,bump.zero_of_le_dist e,zero_mul,zero_sub]

variable {r : ℝ} (hr : 0 < r) (hs : r < 1/2)

include hr hs

theorem negative {w : ℂ} (h : 1/2 ≤ ‖w‖) : localValue r w < 0 := by
  have a : 1/4 - ‖w‖ ^ 2 ≤ 0 := by nlinarith
  have b : 0 < 1/4 - r^2 := by nlinarith
  exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos bump.nonneg a).trans_lt b)

theorem nonpos (w : ℂ) : localValue r w ≤ 0 ↔ r ≤ ‖w‖ := by
  rcases le_total ‖w‖ (1/2) with h|h
  · rw [near _ h,sub_nonpos]
    exact sq_le_sq₀ hr.le (norm_nonneg _)
  exact iff_of_true (negative hr hs h).le (hs.le.trans h)

theorem zero (w : ℂ) : localValue r w = 0 ↔ ‖w‖ = r := by
  rcases le_total ‖w‖ (1/2) with h|h
  · rw [near _ h,sub_eq_zero,sq_eq_sq₀ hr.le (norm_nonneg _),eq_comm]
  exact iff_of_false (negative hr hs h).ne (hs.trans_le h).ne'

end Stop

namespace Tubes
variable {n m : ℕ} {L : Link n m} (T : Tubes L)

open scoped Classical in
def stop (i : Fin m) (r : ℝ) (y : S (n+2)) : ℝ :=
  if y ∈ range (T.map i) then Stop.localValue r (T.inverse i y).2 else -(1/4-r^2)

@[simp] theorem stop_map (i : Fin m) (r : ℝ) (p : S n × ℂ) :
    T.stop i r (T.map i p) = Stop.localValue r p.2 := by
  rw [stop,ite_eq_left (mem_range_self p),T.inverse_left]

theorem stop_far (i : Fin m) (r : ℝ) {y : S (n+2)} (h : y ∉ T.solid i) :
    T.stop i r y = -(1/4-r^2) := by
  by_cases e : y ∈ range (T.map i)
  · obtain ⟨p,rfl⟩ := e
    rw [T.stop_map]
    exact Stop.far r (le_of_not_ge (fun a => h ((T.in_solid i p).mpr a)))
  rw [stop,ite_eq_right e]

theorem stop_smooth (ht : T.Smooth) (i : Fin m) (r : ℝ) :
    ContMDiff (𝓡 (n+2)) 𝓘(ℝ,ℝ) ∞ (T.stop i r) := by
  intro y
  by_cases e : y ∈ range (T.map i)
  · obtain ⟨p,rfl⟩ := e
    have a := (Stop.smooth r).contMDiff.contMDiffAt.comp
      (T.map i p) (f := fun y => (T.inverse i y).2) (T.inverse_smooth ht i p).snd
    apply a.congr_of_eventuallyEq
    filter_upwards [(T.op i).isOpen_range.mem_nhds (mem_range_self p)] with z hz
    exact ite_eq_left hz
  have a : y ∈ (T.solid i)ᶜ := fun b => e (T.solid_sub i b)
  apply (contMDiffAt_const (c := -(1/4-r^2))).congr_of_eventuallyEq
  filter_upwards [(T.compact_solid i).isClosed.isOpen_compl.mem_nhds a] with z hz
  exact T.stop_far i r hz

variable {r : ℝ}

theorem stop_core (i : Fin m) (h : 0 < r) {x} (a : x ∈ L.component i) :
    0 < T.stop i r x := by
  obtain ⟨u,rfl⟩ := a
  rw [← T.core,T.stop_map,Stop.near _ (by simp)]
  simpa using sq_pos_of_pos h

theorem stop_nonpos (i : Fin m) (hr : 0 < r) (hs : r < 1/2) (x : S (n+2)) :
    T.stop i r x ≤ 0 ↔ x ∉ T.smallOpen i r := by
  by_cases e : x ∈ range (T.map i)
  · obtain ⟨p,rfl⟩ := e
    rw [T.stop_map,Stop.nonpos hr hs,smallOpen,(T.op i).injective.mem_set_image]
    simp
  rw [stop,ite_eq_right e]
  exact iff_of_true (by nlinarith) (fun h => e (image_subset_range _ _ h))

theorem stop_zero (i : Fin m) (hr : 0 < r) (hs : r < 1/2) (x : S (n+2)) :
    T.stop i r x = 0 ↔ ∃ p, T.map i p = x ∧ ‖p.2‖ = r := by
  constructor
  · intro k
    by_cases e : x ∈ range (T.map i)
    · obtain ⟨p,rfl⟩ := e
      rw [T.stop_map,Stop.zero hr hs] at k
      exact ⟨p,rfl,k⟩
    rw [stop,ite_eq_right e] at k
    exfalso
    nlinarith
  rintro ⟨p,rfl,k⟩
  rw [T.stop_map,Stop.zero hr hs]
  exact k

end Tubes
end Brunnian.AppendixTube
