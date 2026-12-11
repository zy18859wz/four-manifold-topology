import SurfaceConcordance.BandSixMotion

/-! The positive edge of a single normal band chart gives an annular
chart of the embedded surface. We unroll its circle for smoothness. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]

attribute [local instance] angularAtlas angularManifold productAtlas productManifold

variable [ChartedSpace (Euc 3) N] {b : Cylinder → N} {T O : Set N} (d : Normal b T O)

abbrev Triple := Plane × ℝ
def unwind3 (p : Triple) : Model := (angle p.1.1,p.2,p.1.2)

theorem unwind3_surj : Function.Surjective unwind3 := by
  rintro ⟨x,s,t⟩
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨((a,t),s),rfl⟩

theorem unwind3_smooth : ContMDiff 𝓘(ℝ,Triple) mc ∞ unwind3 :=
  (angle_smooth.comp (show ContDiff ℝ ∞ (fun x : Triple => x.1.1) by fun_prop).contMDiff).prodMk
    (show ContDiff ℝ ∞ (fun x : Triple => (x.2,x.1.2)) by fun_prop).contMDiff

def rimMap (z : Model) := d.N ((z.1,d.u (1+radius z.2.2)),z.2.1)
def enter (z : Triple) : Triple := ((z.1.1,d.u (1+radius z.1.2)),z.2)
def leave (z : Triple) : Triple := ((z.1.1,radius.back (d.u.back z.1.2-1)),z.2)

theorem positive (t : ℝ) : 0 < 1 + radius t := by
  have h : radius t ∈ Metric.ball (0:ℝ) (1/8) := Scale.small_mem _ _ _
  rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_lt] at h
  linarith [h.1]

theorem rim_inj : Function.Injective (rimMap d) := by
  rintro ⟨x,s,t⟩ ⟨y,r,w⟩ e
  rcases (d.fib x (1+radius t) s y (1+radius w) r).mp e with ⟨rfl,h,rfl⟩|⟨_,h,_⟩
  · rw [radius.inj (add_left_cancel h)]
  · linarith [positive w,positive t]

theorem rim_hit (z : Model) : rimMap d z ∈ T ↔ z.2.2 = 0 := by
  rw [rimMap,d.seam,or_iff_right (by linarith [positive z.2.2])]
  exact ⟨fun h => radius.inj (by rw [radius.zero]; linarith),fun h => by rw [h,radius.zero,add_zero]⟩

theorem rim_edge (x : Ang) : rimMap d (x,0,0) = b (x,1) := by
  change d.N ((x,d.u (1+radius 0)),0) = _
  rw [radius.zero,add_zero,d.one]
  exact d.middle _ _ ⟨mem_univ _,by norm_num,le_rfl⟩

theorem enter_smooth : ContDiff ℝ ∞ (enter d) := by
  have su := d.u.smooth
  have sr := radius.smooth
  unfold enter
  fun_prop

theorem rim_etale : Patch.Etale (n:=3) (rimMap d ∘ unwind3) := by
  have germ (x : Triple) : RegularAt 3 d.raw (enter d x) := d.germ (x.1.1,1+radius x.1.2) x.2
  change Patch.Etale (n:=3) (d.raw ∘ enter d)
  refine ⟨fun x => (germ x).smooth.comp x ((enter_smooth d).contMDiff x),?_⟩
  intro x
  obtain ⟨q,hq,eq,r,l⟩ := (germ x).inverse
  have inv (y : Triple) : leave d (enter d y) = y := by simp [leave,enter,Scale.inv]
  have back : ContDiffAt ℝ ∞ (leave d) (enter d x) := by
    have hu : ContDiffAt ℝ ∞ d.u.back (enter d x).1.2 := (d.u.localInv _).1
    have hr : ContDiffAt ℝ ∞ radius.back (d.u.back (enter d x).1.2-1) := by
      simp only [enter,Scale.inv,add_sub_cancel_left]
      exact (radius.localInv _).1
    have smt : ContDiffAt ℝ ∞ (fun p : Triple => d.u.back p.1.2 - 1) (enter d x) :=
      (hu.comp (enter d x) (f:=fun p : Triple => p.1.2) (by fun_prop)).sub contDiffAt_const
    have ht := hr.comp (enter d x) (f:=fun p : Triple => d.u.back p.1.2 - 1) smt
    exact ((show ContDiffAt ℝ ∞ (fun p : Triple => p.1.1) (enter d x) by fun_prop).prodMk ht).prodMk
      contDiffAt_snd
  have right : enter d ∘ leave d =ᶠ[𝓝 (enter d x)] id := by
    have hu : d.u ∘ d.u.back =ᶠ[𝓝 (enter d x).1.2] id := (d.u.localInv _).2
    have dx : ContinuousAt (fun p : Triple => d.u.back p.1.2 - 1) (enter d x) :=
      (((d.u.localInv _).1.continuousAt.comp (f:=fun p : Triple => p.1.2)
        (continuousAt_fst.snd (x:=enter d x)))).sub continuousAt_const
    have hr : radius ∘ radius.back =ᶠ[𝓝 (d.u.back (enter d x).1.2 - 1)] id := by
      simp only [enter,Scale.inv,add_sub_cancel_left]
      exact (radius.localInv _).2
    filter_upwards [continuousAt_fst.snd.eventually hu,dx.eventually hr] with y hy hz
    change radius (radius.back (d.u.back y.1.2 - 1)) = d.u.back y.1.2 - 1 at hz
    change d.u (d.u.back y.1.2) = y.1.2 at hy
    simp [leave,enter,hz,hy]
  refine ⟨leave d ∘ q,?_,by rw [Function.comp_apply,Function.comp_apply,eq,inv],?_,?_⟩
  · exact (show ContDiffAt ℝ ∞ (leave d) (q (d.raw (enter d x))) by rwa [eq]).contMDiffAt.comp _ hq
  · have rk : enter d ∘ leave d =ᶠ[𝓝 (q (d.raw (enter d x)))] id := by rwa [eq]
    filter_upwards [r,hq.continuousAt.eventually rk] with y hy hy'
    exact (congrArg d.raw hy').trans hy
  · filter_upwards [(enter_smooth d).continuous.continuousAt.eventually l] with y hy
    exact (congrArg (leave d) hy).trans (inv y)

end SurfaceConcordance.GraphBuild.Separation

