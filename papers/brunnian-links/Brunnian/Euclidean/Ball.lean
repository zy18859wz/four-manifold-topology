module

public import Brunnian.StandardSphere.Coordinates
public import Brunnian.Appendix.NormalPlane
public import Brunnian.Germs.Patch
public import Brunnian.Partner.DiskEdges
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Rescaling normal coordinates into the open four-ball

The two normal coordinates come first in a tube and last in a chart
of a pair. Reflection of the second normal coordinate accounts for
the chosen orientation of the coordinate circle.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Euclidean
open Set Function StandardSphere Appendix KnotUnits.Stereo

def rotate : Model 2 ≃L[ℝ] E 4 := LinearEquiv.toContinuousLinearEquiv {
  toFun := fun x => WithLp.toLp 2 ![x.2.1,-x.2.2,x.1 0,x.1 1]
  invFun := fun y => (WithLp.toLp 2 ![y 2,y 3],y 0,-y 1)
  map_add' := by
    intro x y
    ext j
    fin_cases j <;> simp [add_comm]
  map_smul' := by
    intro r x
    ext j
    fin_cases j <;> simp
  left_inv := by
    rintro ⟨x,a,b⟩
    apply Prod.ext
    · ext j
      fin_cases j <;> rfl
    · exact Prod.ext rfl (neg_neg _)
  right_inv := by
    intro y
    ext j
    fin_cases j <;> simp }

def insideBall {d : ℕ} (hd : d ≤ 10) :
    ↥(Metric.ball (0 : E d) 1) ≃ₜ ↥(inside d (disk d)) where
  toFun x := ⟨pad d x.val, inside_disk_iff.mpr ⟨pad_plane _,by
    rw [← norm_sq_trim hd,trim_pad]
    nlinarith [norm_nonneg x.val,mem_ball_zero_iff.mp x.property]⟩⟩
  invFun x := ⟨trim hd x.val,mem_ball_zero_iff.mpr (by
    have h := (inside_disk_iff.mp x.property).2
    rw [← norm_sq_trim hd] at h
    nlinarith)⟩
  left_inv x := Subtype.ext (trim_pad hd x.val)
  right_inv x := Subtype.ext (pad_trim hd (inside_disk_iff.mp x.property).1)
  continuous_toFun := ((pad d).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((trim hd).continuous.comp continuous_subtype_val).subtype_mk _

def compress : Model 2 ≃ₜ ↥(int4 (disk 4)) :=
  (rotate.toHomeomorph.trans Homeomorph.unitBall).trans (insideBall (by decide))

theorem compress_eq (z : Model 2) :
    (compress z).val = (Real.sqrt (1 + ‖rotate z‖^2))⁻¹ • pad 4 (rotate z) := by
  change pad 4 ((Homeomorph.unitBall (rotate z)).val) = _
  rw [Homeomorph.unitBall_apply_coe,OpenPartialHomeomorph.univUnitBall_apply,map_smul]

theorem compress_belt (u : E 2) (v : ℝ × ℝ) :
    Germs.patch 1 (compress (u,v)).val ∈ belt ↔ v = 0 := by
  rw [Germs.patch_core (by norm_num) (inside_subset (compress (u,v)).property),compress_eq]
  let s := (Real.sqrt (1 + ‖rotate (u,v)‖^2))⁻¹
  have hs : s ≠ 0 := by unfold s; positivity
  change (s * v.1 = 0 ∧ s * -v.2 = 0) ↔ v = 0
  simp only [mul_eq_zero,hs,false_or,neg_eq_zero]
  exact ⟨fun h => Prod.ext h.1 h.2,fun h => h ▸ ⟨rfl,rfl⟩⟩

theorem core_norm (z : CircleMap.S) :
    ‖rotate (Hollow.core 2 z).val‖^2 = 1 := by
  rw [← trim_pad (by decide : 4 ≤ 10) (rotate _),norm_sq_trim,sq4]
  change z.val 0 ^ 2 + (- -z.val 1)^2 + (0:ℝ)^2 + 0^2 = 1
  simpa only [neg_neg,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,← squareSum02]
    using z.property.2

def radius : ℝ := (Real.sqrt (1 + 1))⁻¹ / 2

theorem radius_pos : 0 < radius := by unfold radius; positivity

theorem radius_le : radius ≤ 1 := by
  unfold radius
  have h : 1 ≤ Real.sqrt (1+1) := Real.one_le_sqrt.mpr (by norm_num)
  linarith [inv_le_one_of_one_le₀ h]

theorem compress_core (z : CircleMap.S) :
    Germs.patch 1 (compress (Hollow.core 2 z).val).val =
      pt (radius * z.val 0) (radius * z.val 1) 1 0 0 := by
  rw [compress_eq,core_norm,Germs.patch,Germs.gap]
  let s := (Real.sqrt (1 + 1))⁻¹
  change pt (s*z.val 0/2) (s*(- -z.val 1)/2) (1*Real.sqrt (1-(s*0/2)^2-(s*0/2)^2))
    (s*0/2) (s*0/2) = pt (s/2*z.val 0) (s/2*z.val 1) 1 0 0
  simp only [neg_neg,mul_zero,zero_div,zero_pow (by decide : (2:ℕ) ≠ 0),
    sub_zero,Real.sqrt_one,mul_one]
  congr 1 <;> ring

end Brunnian.Euclidean
