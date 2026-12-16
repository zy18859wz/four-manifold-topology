module

public import Brunnian.Germs.Stereo

/-!
# A common ball chart for both parametrizations

Use a graph over the two normal and two free sphere coordinates.
The graph is smooth on a neighborhood of the closed four-ball.
Near the chosen pole it is the inverse of the projection used for
the determinant calculation.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Germs
open Set Function Filter Topology KnotUnits Stereo
open scoped ContDiff

variable {s : ℝ} {x : V} {f : Space → V}

def gap (x : V) := 1 - (x 2 / 2)^2 - (x 3 / 2)^2

def patch (s : ℝ) (x : V) : V :=
  pt (x 0/2) (x 1/2) (s * √(gap x)) (x 2/2) (x 3/2)

theorem gap_pos (h : x ∈ disk 4) : 0 < gap x := by
  have e := h.2
  rw [sq4] at e
  unfold gap
  nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]

theorem patch_maps (hs : s^2 = 1) : MapsTo (patch s) (disk 4) cap := by
  intro y hy
  refine ⟨pt_plane _ _ _ _ _,?_,?_⟩
  · have e := hy.2
    rw [sq4] at e
    rw [squareSum02]
    change (y 0/2)^2 + (y 1/2)^2 ≤ 1
    nlinarith [sq_nonneg (y 2),sq_nonneg (y 3)]
  · rw [squareSum25]
    change (s * √(gap y))^2 + (y 2/2)^2 + (y 3/2)^2 = 1
    rw [mul_pow,hs,Real.sq_sqrt (gap_pos hy).le]
    unfold gap
    ring

theorem patch_smooth (s : ℝ) : SmoothOn (patch s) (disk 4) := by
  let U := {x : V | 0 < gap x}
  have g : ContDiff ℝ ∞ gap := by unfold gap; fun_prop
  have o : IsOpen U := isOpen_lt continuous_const g.continuous
  have sm : ContDiffOn ℝ ∞ (patch s) U := by
    have k : ContDiffOn ℝ ∞ (fun x => s * √(gap x)) U :=
      contDiffOn_const.mul (g.contDiffOn.sqrt (fun y h => (show 0 < gap y from h).ne'))
    exact smooth_pt (by fun_prop) (by fun_prop) k (by fun_prop) (by fun_prop)
  exact fun _ h => ⟨U,o,gap_pos h,patch s,sm,fun _ _ => rfl⟩

theorem patch_embedding (hs : s^2 = 1) : IsEmb (patch s) (disk 4) cap := by
  refine ⟨patch_maps hs,patch_smooth s,write ∘ project,?_,
    .of_contDiff (write_smooth.comp project.contDiff)⟩
  intro y hy
  have eq : project (patch s y) = read y := by
    rw [project_apply]
    change ((2*(y 0/2),2*(y 1/2)),(2*(y 2/2),2*(y 3/2))) = _
    unfold read
    ext <;> ring
  rw [comp_apply,eq,write_read hy.1]

theorem patch_core (hs : s^2 = 1) (hx : x ∈ disk 4) :
    patch s x ∈ belt ↔ x 0 = 0 ∧ x 1 = 0 := by
  change (patch s x ∈ cap ∧ x 0/2 = 0 ∧ x 1/2 = 0) ↔ _
  simp [patch_maps hs hx]

theorem patch_proj (hs : s^2 = 1) (h : x ∈ cap) (hx : 0 < s * x 2) :
    patch s (write (project x)) = x := by
  have e := h.2.2
  rw [squareSum25] at e
  have eq : gap (write (project x)) = (s * x 2)^2 := by
    change 1 - (2*x 3/2)^2 - (2*x 4/2)^2 = _
    rw [mul_pow,hs]
    linarith
  rw [patch,eq,Real.sqrt_sq hx.le,← mul_assoc,← pow_two,hs,one_mul]
  change pt (2*x 0/2) (2*x 1/2) (x 2) (2*x 3/2) (2*x 4/2) = x
  simpa using unpack h.1

theorem at_pole (hs : s^2 = 1) (z : f 0 = pt 0 0 s 0 0)
    (sm : ∃ U, IsOpen U ∧ (0 : Space) ∈ U ∧ ContDiffOn ℝ ∞ f U)
    (sg : Signs s f) (h : ∀ᶠ x in 𝓝 (0 : Space), f x ∈ cap ∧
      (x.1 = 0 → f x ∈ belt)) :
    Adapted (project ∘ f) ∧
      ∀ᶠ x in 𝓝 (0 : Space), patch s (write (project (f x))) = f x := by
  obtain ⟨U,op,m,k⟩ := sm
  have d := k.contDiffAt (op.mem_nhds m)
  obtain ⟨p,q⟩ := (project_signs (d.differentiableAt (by simp)) z hs).mp sg
  obtain ⟨A,sub,a,o⟩ := mem_nhds_iff.mp (inter_mem (op.mem_nhds m) h)
  refine ⟨⟨project_center z,⟨A,a,o,project.contDiff.comp_contDiffOn
    (k.mono (fun _ hx => (sub hx).1)),?_⟩,p,q⟩,?_⟩
  · intro y hy eq
    have r := (sub hy).2.2 eq
    simp [project_apply,r.2.1,r.2.2]
  · have cont : ContinuousAt (fun x => s * f x 2) 0 :=
      continuousAt_const.mul ((continuous_apply _).continuousAt.comp d.continuousAt)
    have pos : 0 < s * f 0 2 := by rw [z]; change 0 < s*s; rw [← pow_two,hs]; exact zero_lt_one
    filter_upwards [h,cont.eventually (lt_mem_nhds pos)] with y hy pr
    exact patch_proj hs hy.1 pr

end Brunnian.Germs
