import EmbeddedSurfaces.Geometry.SeedPageCover
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! A smooth descending height coordinate for the vertical surgery collar.
Both it and its inverse are smooth at the core. -/
noncomputable section
open Set Real Topology
open scoped ContDiff
namespace EmbeddedSurfaces.Geometry.Seed.VerticalHeight
open PageCover
private def width : ℝ := 3*π
private theorem positive : 0<width := mul_pos (by norm_num) pi_pos

def readHeight (x : ℝ) := 1/2 - arctan x / width
def readAxis (t : ℝ) := tan ((1/2-t)*width)

private theorem strip {v : ℝ} (h : -(π/2)<v ∧ v<π/2) :
    (1/2-v/width) ∈ Ioo (1/3:ℝ) (2/3) := by
  have lo : -(1/6:ℝ)<v/width := (lt_div_iff₀ positive).mpr (by dsimp [width]; linarith [h.1])
  have hi : v/width<(1/6:ℝ) := (div_lt_iff₀ positive).mpr (by dsimp [width]; linarith [h.2])
  constructor <;> linarith

private theorem sector {t : ℝ} (h : t ∈ Ioo (1/3:ℝ) (2/3)) :
    ((1/2-t)*width) ∈ Ioo (-(π/2)) (π/2) := by
  have l := mul_lt_mul_of_pos_right (show -(1/6:ℝ)<1/2-t by linarith [h.2]) positive
  have r := mul_lt_mul_of_pos_right (show 1/2-t<(1/6:ℝ) by linarith [h.1]) positive
  dsimp [width] at l r ⊢
  constructor <;> linarith

theorem height_smooth : ContDiff ℝ ∞ readHeight :=
  contDiff_const.sub (Real.contDiff_arctan.div_const width)

theorem axis_smooth : ContDiffOn ℝ ∞ readAxis (Ioo (1/3:ℝ) (2/3)) := by
  intro t ht
  have h := sector ht
  exact ((Real.contDiffAt_tan.mpr ((Real.cos_pos_of_mem_Ioo h).ne')).comp t
    ((contDiffAt_const.sub contDiffAt_id).mul contDiffAt_const)).contDiffWithinAt

def parametrization : ℝ ≃ₜ Middle where
  toFun u := ⟨readHeight u,strip (arctan_mem_Ioo u)⟩
  invFun t := readAxis t.val
  left_inv u := by
    change tan ((1/2-(1/2-arctan u/width))*width)=u
    rw [sub_sub_cancel,div_mul_cancel₀ _ positive.ne',tan_arctan]
  right_inv t := by
    apply Subtype.ext
    change 1/2-arctan (tan ((1/2-t.val)*width))/width=t.val
    have b := sector t.property
    rw [arctan_tan b.1 b.2,mul_div_cancel_right₀ _ positive.ne',sub_sub_cancel]
  continuous_toFun := height_smooth.continuous.subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp axis_smooth.continuousOn)

theorem descends : StrictAnti readHeight := fun _ _ h =>
  sub_lt_sub_left (div_lt_div_of_pos_right (Real.arctan_strictMono h) positive) _

theorem midpoint : readHeight 0=1/2 := by simp [readHeight]

end EmbeddedSurfaces.Geometry.Seed.VerticalHeight
