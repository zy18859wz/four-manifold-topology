import EmbeddedSurfaces.Geometry.RimLocal
import EmbeddedSurfaces.Topology.Puncture
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Smooth polar block around the boundary of a flat disk in affine four-space. -/
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace EmbeddedSurfaces.Geometry.Rim.Polar

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨by simp⟩

abbrev beta (δ : ℝ) := OpenPartialHomeomorph.univBall (0:ℝ) δ

theorem beta_mem {δ : ℝ} (h : 0<δ) (x : ℝ) : beta δ x ∈ Metric.ball 0 δ := by
  rw [← OpenPartialHomeomorph.univBall_target 0 h]
  exact (beta δ).map_source (by simp [beta])

private theorem beta_left (δ x : ℝ) : (beta δ).symm (beta δ x) = x :=
  (beta δ).left_inv (by simp [beta])

private theorem beta_right {δ x : ℝ} (h : 0<δ) (hx : x ∈ Metric.ball 0 δ) :
    beta δ ((beta δ).symm x) = x :=
  (beta δ).right_inv (by simpa only [beta,OpenPartialHomeomorph.univBall_target (0:ℝ) h] using hx)

def row (y : Puncture.Four) : ℂ := ⟨y.1.2.1,y.1.2.2⟩

private theorem row_smooth : ContDiff ℝ ∞ row := by
  exact Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_snd.comp contDiff_fst)

def radius (δ : ℝ) (z : ℂ) : ℝ := 1+beta δ (-z.im)

theorem radius_pos {δ : ℝ} (h₀ : 0<δ) (h₁ : δ<1) (z : ℂ) : 0<radius δ z := by
  have h := beta_mem h₀ (-z.im)
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt] at h
  unfold radius; linarith [h.1]

def chart (δ : ℝ) (v : Block) : Puncture.Four :=
  ((beta δ v.2.1,(radius δ v.2.2*(v.1:ℂ).re,radius δ v.2.2*(v.1:ℂ).im)),v.2.2.re)

theorem row_chart (δ : ℝ) (v : Block) : row (chart δ v) = radius δ v.2.2 • (v.1:ℂ) := by
  apply Complex.ext <;> simp [row,chart,Complex.real_smul] 

theorem row_norm {δ : ℝ} (h₀ : 0<δ) (h₁ : δ<1) (v : Block) :
    ‖row (chart δ v)‖ = 1+beta δ (-v.2.2.im) := by
  rw [row_chart,norm_smul,Real.norm_eq_abs,abs_of_pos (radius_pos h₀ h₁ _),Circle.norm_coe,mul_one]
  rfl

def image (δ : ℝ) : Set Puncture.Four := {y | y.1.1 ∈ Metric.ball 0 δ ∧ ‖row y‖-1 ∈ Metric.ball 0 δ}

theorem image_open (δ : ℝ) : IsOpen (image δ) :=
  (Metric.isOpen_ball.preimage (continuous_fst.comp continuous_fst)).inter
    (Metric.isOpen_ball.preimage ((continuous_norm.comp row_smooth.continuous).sub continuous_const))

private theorem row_nonzero {δ : ℝ} (h₁ : δ<1) {y : Puncture.Four} (h : y ∈ image δ) : row y ≠ 0 := by
  have hb := h.2
  rintro eqn
  simp [eqn,Metric.mem_ball] at hb
  linarith

private def unitRow (w : ℂ) : Circle :=
  if h : w ≠ 0 then ⟨‖w‖⁻¹ • w,by apply mem_sphere_zero_iff_norm.mpr; simp [norm_ne_zero_iff.mpr h]⟩ else 1

private theorem unitRow_val {w : ℂ} (h : w ≠ 0) : ((unitRow w:Circle):ℂ) = ‖w‖⁻¹ • w := by
  simp [unitRow,h]

private theorem unitRow_smooth {w : ℂ} (h : w ≠ 0) :
    ContMDiffAt 𝓘(ℝ,ℂ) (𝓡 1) ∞ unitRow w := by
  let U : TopologicalSpace.Opens ℂ := ⟨{v | v ≠ 0},isOpen_ne_fun continuous_id continuous_const⟩
  have hs : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun z : U => ‖z.val‖⁻¹ • z.val) := by
    intro z
    have hz := (contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (U := U) (n := ∞)).contMDiffAt (x := z)
    exact (((contDiffAt_norm ℝ (show z.val ≠ 0 from z.property)).contMDiffAt.comp z hz).inv₀
      (norm_ne_zero_iff.mpr z.property)).smul hz
  have ha (z : U) : ‖z.val‖⁻¹ • z.val ∈ Metric.sphere (0:ℂ) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    simp [norm_ne_zero_iff.mpr (show z.val ≠ 0 from z.property)]
  have hsphere := hs.codRestrict_sphere (n := 1) ha
  apply (contMDiffAt_subtype_iff (U := U) (f := unitRow) (x := ⟨w,h⟩)).mp
  have eqn : (fun z : U => unitRow (z:ℂ)) = (fun z : U => (⟨_,ha z⟩ : Circle)) :=
    funext (fun z => Subtype.ext (unitRow_val z.property))
  rw [eqn]
  exact hsphere.contMDiffAt

def inverse (δ : ℝ) (v : Puncture.Four) : Block :=
  (unitRow (row v),(beta δ).symm v.1.1,⟨v.2,-(beta δ).symm (‖row v‖-1)⟩)

private theorem chart_smooth (δ : ℝ) : ContMDiff blockModel 𝓘(ℝ,Puncture.Four) ∞ (chart δ) := by
  have s : ContMDiff blockModel sliceModel ∞ (fun v : Block => v.2) := contMDiff_snd
  have u := (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ) (n := ∞)).contMDiff.comp s
  have z := (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (n := ∞)).contMDiff.comp s
  have θ : ContMDiff blockModel 𝓘(ℝ,ℂ) ∞ (fun v : Block => (v.1:ℂ)) := (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_fst
  have b : ContDiff ℝ ∞ (beta δ) := OpenPartialHomeomorph.contDiff_univBall
  have ρ : ContMDiff blockModel 𝓘(ℝ,ℝ) ∞ (fun v : Block => radius δ v.2.2) := contMDiff_const.add (b.contMDiff.comp (Complex.imCLM.contDiff.contMDiff.comp z).neg)
  exact ((b.contMDiff.comp u).prodMk_space
    ((ρ.smul (Complex.reCLM.contDiff.contMDiff.comp θ)).prodMk_space
      (ρ.smul (Complex.imCLM.contDiff.contMDiff.comp θ)))).prodMk_space (Complex.reCLM.contDiff.contMDiff.comp z)

private theorem inverse_smooth {δ : ℝ} (h₁ : δ<1) :
    ContMDiffOn 𝓘(ℝ,Puncture.Four) blockModel ∞ (inverse δ) (image δ) := by
  intro y hy
  have hw := row_nonzero h₁ hy
  have hr := row_smooth.contMDiff.contMDiffAt (x := y)
  have θ := (unitRow_smooth hw).comp y hr
  have b (x : ℝ) (hx : x ∈ Metric.ball 0 δ) : ContDiffAt ℝ ∞ (beta δ).symm x :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have u := (b _ hy.1).comp y ((contDiff_fst.comp contDiff_fst).contDiffAt)
  have v := (b _ hy.2).comp y (((contDiffAt_norm ℝ hw).comp y (row_smooth.contDiffAt)).sub contDiffAt_const)
  have w := Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp y (contDiffAt_snd.prodMk v.neg)
  exact (θ.prodMk ((u.prodMk w).contMDiffAt)).contMDiffWithinAt

/-- Cartesian polar block in a tube of width δ about the boundary circle of the disk. -/
def block (δ : ℝ) (h₀ : 0<δ) (h₁ : δ<1) :
    PartialDiffeomorph blockModel 𝓘(ℝ,Puncture.Four) Block Puncture.Four ∞ where
  toFun := chart δ
  invFun := inverse δ
  source := univ
  target := image δ
  map_source' x _ := ⟨beta_mem h₀ _,by rw [row_norm h₀ h₁]; simpa using beta_mem h₀ (-x.2.2.im)⟩
  map_target' _ _ := trivial
  left_inv' x _ := by
    have hw : row (chart δ x) ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [row_norm h₀ h₁]; exact (radius_pos h₀ h₁ _).ne'
    have hd : unitRow (row (chart δ x)) = x.1 := by
      apply Subtype.ext
      rw [unitRow_val hw,row_norm h₀ h₁,row_chart,smul_smul]
      change ((radius δ x.2.2)⁻¹*radius δ x.2.2) • (x.1:ℂ) = _
      rw [inv_mul_cancel₀ (radius_pos h₀ h₁ _).ne',one_smul]
    apply Prod.ext hd
    apply Prod.ext (beta_left δ _)
    apply Complex.ext
    · rfl
    · change -(beta δ).symm (‖row (chart δ x)‖-1)=x.2.2.im
      rw [row_norm h₀ h₁]; simp
  right_inv' y hy := by
    have hw := row_nonzero h₁ hy
    have hr : radius δ (inverse δ y).2.2 = ‖row y‖ := by
      change 1+beta δ (-(-(beta δ).symm (‖row y‖-1)))=_
      rw [neg_neg,beta_right h₀ hy.2]; ring
    have heq : row (chart δ (inverse δ y)) = row y := by
      rw [row_chart,hr]
      change ‖row y‖ • ((unitRow (row y):Circle):ℂ) = _
      rw [unitRow_val hw,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw),one_smul]
    exact Prod.ext (Prod.ext (beta_right h₀ hy.1)
      (Prod.ext (congrArg Complex.re heq) (congrArg Complex.im heq))) rfl
  open_source := isOpen_univ
  open_target := image_open δ
  contMDiffOn_toFun := (chart_smooth δ).contMDiffOn
  contMDiffOn_invFun := inverse_smooth h₁

@[simp] theorem block_full (δ : ℝ) (h₀ : 0<δ) (h₁ : δ<1) : (block δ h₀ h₁).source = univ := rfl
@[simp] theorem block_target (δ : ℝ) (h₀ : 0<δ) (h₁ : δ<1) : (block δ h₀ h₁).target = image δ := rfl
theorem block_apply (δ : ℝ) (h₀ : 0<δ) (h₁ : δ<1) (θ : Circle) (u : ℝ) (z : ℂ) :
    block δ h₀ h₁ (θ,u,z) =
      ((beta δ u,((1+beta δ (-z.im))*(θ:ℂ).re,(1+beta δ (-z.im))*(θ:ℂ).im)),z.re) := rfl

theorem block_real (δ : ℝ) (h₀ : 0<δ) (h₁ : δ<1) (θ : Circle) (u r : ℝ) :
    block δ h₀ h₁ (θ,u,(r:ℂ)) = ((beta δ u,((θ:ℂ).re,(θ:ℂ).im)),r) := by
  simp [block_apply,beta,OpenPartialHomeomorph.univBall_apply_zero]

theorem block_zero (δ : ℝ) (h₀ : 0<δ) (h₁ : δ<1) (θ : Circle) (u : ℝ) :
    block δ h₀ h₁ (θ,u,0) = ((beta δ u,((θ:ℂ).re,(θ:ℂ).im)),0) := by
  simpa only [Complex.ofReal_zero] using block_real δ h₀ h₁ θ u 0

end EmbeddedSurfaces.Geometry.Rim.Polar
