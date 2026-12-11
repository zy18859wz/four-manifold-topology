import SurfaceConcordance.MoveTubeInput
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Odd smooth reparametrizations with prescribed boundary and range control. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}

open Metric OpenPartialHomeomorph

structure Scale where
  toFun : ℝ → ℝ
  back : ℝ → ℝ
  zero : toFun 0 = 0
  odd : ∀ t, toFun (-t) = -toFun t
  smooth : ContDiff ℝ ∞ toFun
  inv : ∀ t, back (toFun t) = t
  localInv : ∀ t, ContDiffAt ℝ ∞ back (toFun t) ∧ toFun ∘ back =ᶠ[𝓝 (toFun t)] id

namespace Scale
instance : CoeFun Scale (fun _ => ℝ → ℝ) := ⟨toFun⟩

theorem inj (s : Scale) : Function.Injective s := Function.LeftInverse.injective s.inv

def small (r : ℝ) (hr : 0 < r) : Scale where
  toFun := univBall (0:ℝ) r
  back := (univBall (0:ℝ) r).symm
  zero := univBall_apply_zero _ _
  odd := by
    intro t
    rw [univBall,dif_pos hr]
    change unitBallBall (0:ℝ) r hr (univUnitBall (-t)) =
      -unitBallBall (0:ℝ) r hr (univUnitBall t)
    simp [univUnitBall_apply]
  smooth := contDiff_univBall
  inv t := (univBall (0:ℝ) r).left_inv (by simp)
  localInv t := by
    let u := univBall (0:ℝ) r
    have h : u.target ∈ 𝓝 (u t) := u.open_target.mem_nhds (u.map_source (by simp [u]))
    refine ⟨(show ContDiffOn ℝ ∞ u.symm u.target from ?_).contDiffAt h,?_⟩
    · rw [show u.target = ball 0 r from univBall_target _ hr]
      exact contDiffOn_univBall_symm
    filter_upwards [h] with x hx using u.right_inv hx

theorem small_mem (r : ℝ) (hr : 0 < r) (t : ℝ) : small r hr t ∈ ball (0:ℝ) r := by
  rw [← univBall_target (0:ℝ) hr]
  exact (univBall (0:ℝ) r).map_source (by simp)

def rescale (s : Scale) (a : ℝ) (ha : a ≠ 0) : Scale where
  toFun t := s (a*t)
  back y := s.back y / a
  zero := by simp [s.zero]
  odd t := by rw [mul_neg,s.odd]
  smooth := s.smooth.comp (by fun_prop)
  inv t := by rw [s.inv,mul_div_cancel_left₀ _ ha]
  localInv t := by
    refine ⟨(s.localInv _).1.div_const _,?_⟩
    filter_upwards [(s.localInv (a*t)).2] with y hy
    change s (a * (s.back y / a)) = y
    rw [mul_div_cancel₀ _ ha]
    exact hy

theorem transverse {V : Set ℝ} (hn : V ∈ 𝓝 (0:ℝ)) :
    ∃ s : Scale, ∀ t, s t ∈ V := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hn
  exact ⟨small r hr,fun t => h (small_mem r hr t)⟩

theorem axial {V : Set ℝ} (ho : IsOpen V) (hv : Icc (-1:ℝ) 1 ⊆ V) :
    ∃ s : Scale, s 1 = 1 ∧ ∀ t, s t ∈ V := by
  obtain ⟨l,b,⟨hl,hb⟩,hk⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.mem_nhds (hv (left_mem_Icc.mpr (by norm_num))))
  obtain ⟨c,d,⟨hc,hd⟩,hj⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.mem_nhds (hv (right_mem_Icc.mpr (by norm_num))))
  let r := min (-l) d
  have hr : 1 < r := lt_min (by linarith) hd
  have rp : 0 < r := by linarith
  have sub : ball (0:ℝ) r ⊆ V := by
    intro t ht
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_lt] at ht
    have l1 : r ≤ -l := min_le_left _ _
    have l2 : r ≤ d := min_le_right _ _
    by_cases p : t < -1
    · exact hk ⟨by linarith,by linarith⟩
    by_cases q : 1 < t
    · exact hj ⟨by linarith,by linarith⟩
    exact hv ⟨le_of_not_gt p,le_of_not_gt q⟩
  let s := small r rp
  let a := s.back 1
  have ha : s a = 1 := (univBall (0:ℝ) r).right_inv
    (by rw [univBall_target _ rp]; simpa [mem_ball_zero_iff] using hr)
  have nz : a ≠ 0 := by intro e; rw [e,s.zero] at ha; exact zero_ne_one ha
  exact ⟨s.rescale a nz,by change s (a*1) = 1; rwa [mul_one],fun t => sub (small_mem r rp (a*t))⟩

end Scale
end SurfaceConcordance.Band
