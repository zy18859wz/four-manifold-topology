module

public import Brunnian.Germs.Projection

/-!
# Computing the derivative on the two stereographic models

Before doubling in the projection, the normal scale at the center is
5/2 and the tangent scale is 2. The two centers therefore have the
same positive normal determinant and opposite oriented surface areas.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Germs
open Set Function Filter Topology KnotUnits Stereo
open scoped ContDiff

variable {s : ℝ}

theorem written_ball_smooth (s : ℝ) : ContDiff ℝ ∞ (fun x => ball s (write x)) := by
  have h : ContDiff ℝ ∞ r := by unfold r; simp only [sq4]; fun_prop
  obtain ⟨a,b⟩ := smooth_rad h r_nonneg
  have smooth : ContDiff ℝ ∞ (ball s) := by
    rw [← contDiffOn_univ]
    apply smooth_pt
    all_goals first | exact contDiffOn_const.mul b.contDiffOn | exact a.contDiffOn.mul (by fun_prop)
  exact smooth.comp write_smooth

theorem local_smooth (hs : s^2 = 1) : ∃ U : Set Space, IsOpen U ∧ (0 : Space) ∈ U ∧
    ContDiffOn ℝ ∞ (localPoint s) U := by
  have h := written_ball_smooth s
  obtain ⟨T,o,z,w⟩ := small_disk
  have u : Continuous Round.u := by unfold Round.u; simp only [squareSum02]; fun_prop
  let A := {x : Space | Round.u (ball s (write x)) < 16/25}
  have op : IsOpen A := isOpen_lt (u.comp h.continuous) continuous_const
  have m : (0 : Space) ∈ A := by
    change Round.u (ball s (write 0)) < 16/25
    norm_num [Round.u,squareSum02,ball,pt,write]
  refine ⟨T ∩ A,o.inter op,⟨z,m⟩,smooth_open ?_ (o.inter op)⟩
  exact Round.smooth_ki.comp (.of_contDiff h)
    (fun _ hx => ⟨(ball_emb hs).maps (w hx.1),le_of_lt hx.2⟩)

def front (x : Space) : ℝ := 2 * (5/4) * amp (r (write x))
def back (s : ℝ) (x : Space) : ℝ :=
  2 * (√(Round.v (ball s (write x))))⁻¹ * amp (r (write x))

theorem projected (s : ℝ) : project ∘ localPoint s =
    fun x => (front x • x.1,back s x • x.2) := by
  funext x
  let a := amp (r (write x))
  let b := (√(Round.v (ball s (write x))))⁻¹
  change ((2 * (5/4 * (a * x.1.1)),2 * (5/4 * (a * x.1.2))),
    (2 * (b * (a * x.2.1)),2 * (b * (a * x.2.2)))) =
      ((2 * (5/4) * a) • x.1,(2 * b * a) • x.2)
  ext <;> simp [mul_assoc]

theorem amp_smooth : ContDiff ℝ ∞ (fun x => amp (r (write x))) := by
  have h : ContDiff ℝ ∞ r := by unfold r; simp only [sq4]; fun_prop
  exact (smooth_rad h r_nonneg).1.comp write_smooth

theorem radial (hs : s^2 = 1) : Round.v (ball s (write 0)) = 1 := by
  rw [Round.v,squareSum25]
  norm_num [ball,pt,r,sq4,write,ht,hs]

theorem differential (hs : s^2 = 1) (v : Space) :
    fderiv ℝ (project ∘ localPoint s) 0 v = ((5 : ℝ) • v.1,(4 : ℝ) • v.2) := by
  have a : DifferentiableAt ℝ front 0 :=
    (differentiableAt_const _).mul (amp_smooth.differentiable (by simp) _)
  have smooth : ContDiff ℝ ∞ Round.v := by unfold Round.v; simp only [squareSum25]; fun_prop
  have d := (smooth.comp (written_ball_smooth s)).differentiable (by simp) (0 : Space)
  have e : Round.v (ball s (write 0)) ≠ 0 := by rw [radial hs]; exact one_ne_zero
  have ds := d.sqrt e
  have b : DifferentiableAt ℝ (back s) 0 :=
    ((differentiableAt_const _).mul (ds.inv (by
      change √(Round.v (ball s (write 0))) ≠ 0
      rw [radial hs,Real.sqrt_one]
      exact one_ne_zero))).mul (amp_smooth.differentiable (by simp) _)
  have dn := a.hasFDerivAt.smul (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Space)))
  have dt := b.hasFDerivAt.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Space)))
  have f0 : front 0 = 5 := by norm_num [front,amp,r,sq4,write]
  have g0 : back s 0 = 4 := by rw [back,radial hs]; norm_num [amp,r,sq4,write]
  rw [projected,show fderiv ℝ (fun x => (front x • x.1,back s x • x.2)) 0 =
    _ from (dn.prodMk dt).fderiv]
  simp [f0,g0]

/-- Actual signed determinants in the tube. -/
theorem reference_determinants (hs : s^2 = 1) :
    normalDet (localPoint s) = 25/4 ∧ surfaceDet (localPoint s) = 4*s := by
  obtain ⟨_,o,z,sm⟩ := local_smooth hs
  have d := (sm.contDiffAt (o.mem_nhds z)).differentiableAt (by simp)
  have f := project_normal d
  have g := project_tangent d (pole hs) hs
  have p := differential hs
  norm_num [determinant,normal,tangent,p] at f g
  constructor
  · linarith
  · linear_combination -s/4 * g - surfaceDet (localPoint s) * hs

theorem reference_signs (hs : s^2 = 1) : Signs s (localPoint s) := by
  obtain ⟨p,q⟩ := reference_determinants hs
  rw [Signs,p,q]
  exact ⟨by norm_num,by nlinarith⟩

theorem coordinates_of_fixed {X : Four} {K : Tubed X} {b : V → V}
    (hs : s^2 = 1) (h : FixedBall s K b) : InTube K b (localPoint s) := by
  obtain ⟨U,o,z,sm⟩ := local_smooth hs
  obtain ⟨T,a,t,q⟩ := h.germ
  obtain ⟨W,w,i,j⟩ := small_disk
  have near : ∀ᶠ x : Space in 𝓝 0, localPoint s x ∈ cap ∧
      K.tube (localPoint s x) = b (write x) := by
    have t' : write 0 ∈ T := by rwa [write_zero]
    filter_upwards [local_inside hs,w.eventually_mem i,
      write_smooth.continuous.continuousAt.eventually (a.eventually_mem t')] with x hx hw ht
    exact ⟨hx,(q ⟨ht,j hw⟩).symm⟩
  obtain ⟨B,sub,r,y⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds z) near)
  exact ⟨B,r,y,sm.mono (fun _ hx => (sub hx).1),fun _ hx => (sub hx).2⟩

theorem direct_of_fixed {X : Four} {K : Tubed X} {b : V → V}
    (hs : s^2 = 1) (h : FixedBall s K b) : DirectBall s K b :=
  ⟨h.cut,_,coordinates_of_fixed hs h,reference_signs hs⟩

end Brunnian.Germs
