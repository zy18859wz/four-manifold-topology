import SurfaceConcordance.MoveConsequences

/-! The sign in the collar is forced by the rank and the set equalities.
Compare an exterior point to its reflection through the boundary line. -/
noncomputable section
namespace SurfaceConcordance.Band.Intrinsic
open Geometric Set Topology Manifold Filter
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def domain : Set Plane := angular ⁻¹' strip

theorem domain_iff (x : Plane) : x ∈ domain ↔ -1 ≤ x.2 ∧ x.2 ≤ 1 :=
  ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

theorem tangential_zero {F : Plane → ℝ} {x : Plane}
    (hd : DifferentiableAt ℝ F x)
    (h : ∀ᶠ a in 𝓝 x.1, F (a,x.2) = 0) :
    fderiv ℝ F x (1,0) = 0 := by
  have z := (show (fun a => F (a,x.2)) =ᶠ[𝓝 x.1] (fun _ => 0) from h).fderiv_eq (𝕜:=ℝ)
  have d := hd.hasFDerivAt.comp x.1 ((hasFDerivAt_id (𝕜:=ℝ) x.1).prodMk
    (hasFDerivAt_const x.2 x.1 (𝕜:=ℝ)))
  rw [fderiv_const_apply] at z
  exact DFunLike.congr_fun (d.fderiv.symm.trans z) (1:ℝ)

theorem normal_ne {F : Plane → ℝ} {x : Plane}
    (hd : DifferentiableAt ℝ F x) (h : ∀ᶠ a in 𝓝 x.1, F (a,x.2) = 0)
    (ne : fderiv ℝ F x ≠ 0) :
    fderiv ℝ F x (0,1) ≠ 0 := by
  intro z
  apply ne
  apply ContinuousLinearMap.ext
  rintro ⟨a,b⟩
  rw [show ((a,b) : Plane) = a • ((1,0) : Plane) + b • ((0,1) : Plane) by simp,
    map_add,map_smul,map_smul,tangential_zero hd h,z,smul_zero,smul_zero,zero_add]
  rfl

def mirror (x y : Plane) : Plane := (y.1,2*x.2-y.2)

theorem side {F : Plane → ℝ} {x : Plane} (sm : ContDiffAt ℝ ∞ F x)
    (bd : x.2 = -1 ∨ x.2 = 1)
    (zero : ∀ᶠ a in 𝓝 x.1, F (a,x.2) = 0)
    (inside : ∀ᶠ y in 𝓝 x, y ∈ domain → F y ≤ 0)
    (ne : fderiv ℝ F x ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ∈ domain ↔ F y ≤ 0 := by
  let d := fderiv ℝ F x (0,1)
  have dn : d ≠ 0 := normal_ne (sm.differentiableAt (by simp)) zero ne
  have rate := (sm.hasStrictFDerivAt_fderiv (by simp)).isLittleO.def
    (show 0 < |d|/2 from half_pos (abs_pos.mpr dn))
  have toF : Tendsto (fun y : Plane => (y,(y.1,x.2))) (𝓝 x) (𝓝 (x,x)) :=
    (show Continuous (fun y : Plane => (y,(y.1,x.2))) by fun_prop).continuousAt
  have first : Tendsto Prod.fst (𝓝 x) (𝓝 x.1) := continuous_fst.continuousAt
  have sign : ∀ᶠ y in 𝓝 x, F y ≤ 0 → (y.2-x.2)*d ≤ 0 := by
    filter_upwards [toF.eventually rate,first.eventually zero] with y hy h0
    intro bad
    change ‖F y - F (y.1,x.2) - fderiv ℝ F x (y - (y.1,x.2))‖ ≤
      |d| / 2 * ‖y - (y.1,x.2)‖ at hy
    have eq : y - (y.1,x.2) = (y.2-x.2) • ((0,1) : Plane) := by ext <;> simp
    rw [h0,sub_zero,eq,map_smul,smul_eq_mul,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,
      show ‖((0,1) : Plane)‖ = 1 by simp [Prod.norm_def],mul_one] at hy
    change |F y - (y.2-x.2)*d| ≤ _ at hy
    by_contra! pos
    have e : |d|/2 * |y.2-x.2| = (y.2-x.2)*d/2 := by
      rw [show |d|/2 * |y.2-x.2| = (|y.2-x.2| * |d|)/2 by ring,← abs_mul,abs_of_pos pos]
    rw [e] at hy
    linarith [(abs_le.mp hy).1]
  have mir : Tendsto (mirror x) (𝓝 x) (𝓝 x) := by
    have a : Continuous (mirror x) := by unfold mirror; fun_prop
    simpa only [ContinuousAt,show mirror x x = x by ext <;> simp [mirror]; ring] using
      (a.continuousAt (x:=x))
  have snd : Tendsto Prod.snd (𝓝 x) (𝓝 x.2) := continuous_snd.continuousAt
  have close : ∀ᶠ y in 𝓝 x, x.2-1 < y.2 ∧ y.2 < x.2+1 :=
    snd.eventually (Ioo_mem_nhds (by linarith : x.2-1 < x.2) (by linarith : x.2 < x.2+1))
  filter_upwards [inside,sign,mir.eventually sign,mir.eventually inside,close]
    with y hy sy smir imir bounds
  refine ⟨hy,fun le => ?_⟩
  by_contra outside
  have hmir : mirror x y ∈ domain := by
    rw [domain_iff] at outside ⊢
    simp only [mirror]
    rcases bd with e|e
    · have a : y.2 < -1 := lt_of_not_ge fun h => outside ⟨h,by linarith [bounds.2]⟩
      constructor <;> linarith [bounds.1]
    · have a : 1 < y.2 := lt_of_not_ge fun h => outside ⟨by linarith [bounds.1],h⟩
      constructor <;> linarith [bounds.2]
  have a := smir (imir hmir)
  change (2*x.2-y.2-x.2)*d ≤ 0 at a
  have z : (y.2-x.2)*d = 0 := le_antisymm (sy le) (by linarith)
  have e := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right dn)
  apply outside
  rw [domain_iff,e]
  rcases bd with r|r <;> rw [r] <;> norm_num

end SurfaceConcordance.Band.Intrinsic
