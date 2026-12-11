import SurfaceConcordance.SevenExterior
import SurfaceConcordance.MoveSmooth

/-! Two stereographic parametrizations in the *same* orthonormal frame.
The second is obtained by antipodal reflection. -/
noncomputable section
namespace SurfaceConcordance.Handle
open Set Topology Manifold Filter Geometric
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Exterior
open scoped InnerProductSpace
local instance : Fact (Module.finrank ℝ (Euc 3) = 2 + 1) := ⟨by simp [Euc]⟩

def pole (q : Round) : Euc 2 → Round := (stereographic' 2 q).symm
def cap (q : Round) (b : ℝ) (x : Euc 2) := -pole q ((-4/b) • x)

theorem pole_zero (q : Round) : pole q 0 = -q := by
  apply Subtype.ext
  simp [pole,stereographic'_symm_apply]
  <;> norm_num

theorem cap_zero (q : Round) (b : ℝ) : cap q b 0 = q := by simp [cap,pole_zero]

theorem pole_injective (q : Round) : Function.Injective (pole q) := by
  intro x y h
  exact (stereographic' 2 q).symm.injOn (by simp) (by simp) h

theorem cap_injective (q : Round) {b : ℝ} (hb : 0 < b) : Function.Injective (cap q b) := by
  intro x y h
  exact smul_right_injective _ (by exact div_ne_zero (by norm_num) hb.ne' : (-4:ℝ)/b ≠ 0)
    (pole_injective q (neg_injective h))

theorem pole_miss (q : Round) (x : Euc 2) : pole q x ≠ q := by
  have h := (stereographic' 2 q).map_target (show x ∈ _ from by simp)
  simpa [pole] using h

theorem pole_etale (q : Round) : Band.Patch.Etale (n:=2) (pole q) := by
  let c := stereographic' 2 q
  have cm : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Round :=
    IsManifold.subset_maximalAtlas (show c ∈ atlas (Euc 2) Round from ⟨q,rfl⟩)
  have tar (x : Euc 2) : x ∈ c.target := by simp [c]
  refine ⟨fun x => contMDiffAt_symm_of_mem_maximalAtlas cm (tar x),?_⟩
  intro x
  have src := c.map_target (tar x)
  exact ⟨c,contMDiffAt_of_mem_maximalAtlas cm src,c.right_inv (tar x),
    Eventually.mono (show ∀ᶠ z in 𝓝 (c.symm x), z ∈ c.source from c.open_source.mem_nhds src)
      (fun z hz => c.left_inv hz),Eventually.of_forall fun y => c.right_inv (tar y)⟩

theorem cap_etale (q : Round) {b : ℝ} (hb : 0 < b) : Band.Patch.Etale (n:=2) (cap q b) := by
  let l : ℝ := -4/b
  have hl : l ≠ 0 := div_ne_zero (by norm_num) hb.ne'
  have n : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun x : Round => -x) := contMDiff_neg_sphere
  have a : ContDiff ℝ ∞ (fun x : Euc 2 => l • x) := by fun_prop
  have a' : ContDiff ℝ ∞ (fun x : Euc 2 => l⁻¹ • x) := by fun_prop
  refine ⟨n.comp ((pole_etale q).smooth.comp a.contMDiff),?_⟩
  intro x
  obtain ⟨g,h,e,rg,lg⟩ := (pole_etale q).inverse (l • x)
  have en : -cap q b x = pole q (l • x) := neg_neg _
  have h' : ContMDiffAt (𝓡 2) (𝓡 2) ∞ g (-cap q b x) := by rw [en]; exact h
  refine ⟨fun z => l⁻¹ • g (-z),a'.contMDiff.contMDiffAt.comp _ (h'.comp _ (n _)),?_,?_,?_⟩
  · change l⁻¹ • g (-cap q b x) = x
    rw [en,e,inv_smul_smul₀ hl]
  · rw [← en] at rg
    filter_upwards [(n.continuous.continuousAt (x:=cap q b x)).eventually rg] with z hz
    change -pole q (l • l⁻¹ • g (-z)) = z
    rw [smul_inv_smul₀ hl,show pole q (g (-z)) = -z from hz,neg_neg]
  · filter_upwards [(a.continuous.continuousAt (x:=x)).eventually lg] with y hy
    change l⁻¹ • g (- -pole q (l • y)) = y
    rw [neg_neg,show g (pole q (l • y)) = l • y from hy,inv_smul_smul₀ hl]

theorem cap_overlap (q : Round) {b : ℝ} (hb : 0 < b) {x : Euc 2} (hx : x ≠ 0) :
    cap q b x = pole q (b • (‖x‖ ^ 2)⁻¹ • x) := by
  have h := norm_pos_iff.mpr hx
  apply Subtype.ext
  change -((stereographic' 2 q).symm ((-4 / b) • x) : Euc 3) =
    ((stereographic' 2 q).symm (b • (‖x‖ ^ 2)⁻¹ • x) : Euc 3)
  rw [stereographic'_symm_apply,stereographic'_symm_apply]
  simp only [Submodule.norm_coe,LinearIsometryEquiv.norm_map,norm_smul,Real.norm_eq_abs,
    abs_div,abs_neg,abs_mul,abs_of_pos hb,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by positivity : 0 < (‖x‖^2)⁻¹),
    map_smul,Submodule.coe_smul_of_tower,smul_smul,neg_add,← neg_smul]
  congr 2 <;> field_simp <;> ring

end SurfaceConcordance.Handle
