import EmbeddedSurfaces.Geometry.Statements
import Mathlib.Analysis.Normed.Module.Basic

/-! The relative Alexander trick on a closed disk, used after cutting
along the labelled arcs of §12. The construction works on any real normed space. -/
noncomputable section
namespace EmbeddedSurfaces.LabelDisk
open Filter Topology
open scoped unitInterval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Ball (E : Type*) [NormedAddCommGroup E] := {x : E // ‖x‖ ≤ 1}

/-- Radial projection fixing the unit ball. -/
def clamp (x : E) : Ball E :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have hp : 0 < max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,inv_mul_eq_div]
    exact (div_le_one hp).mpr (le_max_right _ _)⟩

theorem clamp_continuous : Continuous (clamp : E → Ball E) :=
  Continuous.subtype_mk ((continuous_const.max continuous_norm).inv₀ (fun x => ne_of_gt
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖))) |>.smul continuous_id) _

theorem clamp_inside (x : Ball E) : clamp x.val = x := by
  apply Subtype.ext
  simp [clamp,max_eq_left x.property]

theorem clamp_boundary {x : E} (hx : 1 ≤ ‖x‖) : ‖(clamp x).val‖ = 1 := by
  have hp : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  simp [clamp,max_eq_right hx,norm_smul,hp.ne']

variable (f : Ball E ≃ₜ Ball E)
def BoundaryFixed : Prop := ∀ x : Ball E, ‖x.val‖ = 1 → f x = x

/-- Extend by the identity beyond the boundary. Radial clamping gives
one continuous formula on the whole space. -/
def delta (x : E) := (f (clamp x)).val - (clamp x).val
def extend (x : E) := x + delta f x

theorem delta_continuous : Continuous (delta f) :=
  (continuous_subtype_val.comp (f.continuous.comp clamp_continuous)).sub (continuous_subtype_val.comp clamp_continuous)

theorem delta_bound (x : E) : ‖delta f x‖ ≤ 2 :=
  (norm_sub_le ..).trans (by linarith [(f (clamp x)).property,(clamp x).property])

theorem extend_inside (x : Ball E) : extend f x.val = (f x).val := by
  simp [extend,delta,clamp_inside]
theorem extend_outside (hb : BoundaryFixed f) {x : E} (hx : 1 ≤ ‖x‖) : extend f x = x := by
  simp [extend,delta,hb _ (clamp_boundary hx)]

omit [NormedSpace ℝ E] in
theorem boundary_symm (hb : BoundaryFixed f) : BoundaryFixed f.symm := fun x hx =>
  f.injective (by rw [f.apply_symm_apply,hb x hx])

theorem extend_leftInverse (hb : BoundaryFixed f) : Function.LeftInverse (extend f.symm) (extend f) := by
  intro x
  by_cases hx : ‖x‖ ≤ 1
  · let v : Ball E := ⟨x,hx⟩
    change extend f.symm (extend f v.val) = v.val
    rw [extend_inside,extend_inside,f.symm_apply_apply]
  · rw [extend_outside f hb (le_of_not_ge hx),extend_outside f.symm (boundary_symm f hb) (le_of_not_ge hx)]

/-- Shrink the support of the extended homeomorphism into radius t. At
t = 0 its displacement is identically zero. -/
def shrink (t : ℝ) (x : E) := x + t • delta f (t⁻¹ • x)

theorem shrink_continuous : Continuous (fun z : ℝ × E => shrink f z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply continuousAt_snd.add
  by_cases hz : z.1 = 0
  · change Tendsto _ (𝓝 z) (𝓝 (z.1 • _))
    rw [hz,zero_smul]
    apply squeeze_zero_norm (a := fun p : ℝ × E => |p.1| * 2)
    · intro p; rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (delta_bound f _) (abs_nonneg _)
    · have hf : Continuous (fun p : ℝ × E => |p.1| * 2) := by fun_prop
      rw [show (0:ℝ) = |z.1| * 2 by simp [hz]]
      exact hf.continuousAt
  · exact continuousAt_fst.smul ((delta_continuous f).continuousAt.comp
      ((continuousAt_fst.inv₀ hz).smul continuousAt_snd))

theorem shrink_nonzero {t : ℝ} (ht : t ≠ 0) (x : E) :
    shrink f t x = t • extend f (t⁻¹ • x) := by
  simp [shrink,extend,smul_add,smul_smul,ht]

theorem shrink_leftInverse (hb : BoundaryFixed f) (t : ℝ) :
    Function.LeftInverse (shrink f.symm t) (shrink f t) := by
  intro x
  by_cases ht : t=0
  · simp [shrink,ht]
  · rw [shrink_nonzero _ ht,shrink_nonzero _ ht,smul_smul,inv_mul_cancel₀ ht,one_smul,
      extend_leftInverse f hb,smul_smul,mul_inv_cancel₀ ht,one_smul]

theorem shrink_boundary (hb : BoundaryFixed f) (t : I) (x : E) (hx : ‖x‖ = 1) :
    shrink f t x = x := by
  by_cases ht : (t:ℝ) = 0
  · simp [shrink,ht]
  · rw [shrink_nonzero f ht,extend_outside f hb,smul_smul,mul_inv_cancel₀ ht,one_smul]
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg t.property.1,hx,mul_one]
    exact (one_le_inv₀ (lt_of_le_of_ne t.property.1 (Ne.symm ht))).mpr t.property.2

theorem shrink_mem (hb : BoundaryFixed f) (t : I) (x : Ball E) : ‖shrink f t x.val‖ ≤ 1 := by
  by_cases ht : (t:ℝ) = 0
  · simpa [shrink,ht] using x.property
  · rw [shrink_nonzero f ht]
    by_cases hi : ‖(t:ℝ)⁻¹ • x.val‖ ≤ 1
    · let v : Ball E := ⟨_,hi⟩
      change ‖(t:ℝ) • extend f v.val‖ ≤ 1
      rw [extend_inside,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
      exact (mul_le_mul_of_nonneg_left (f v).property t.property.1).trans (by simpa using t.property.2)
    · rw [extend_outside f hb (le_of_not_ge hi),smul_smul,mul_inv_cancel₀ ht,one_smul]
      exact x.property

/-- A continuous family of disk homeomorphisms, with joint continuity of
inverses, from the identity to f and relative to the entire boundary. -/
theorem alexander (hb : BoundaryFixed f) :
    ∃ a : Geometry.Family (⊤ : Subgroup (Ball E ≃ₜ Ball E)),
      a.atTime 0 = 1 ∧ (a.atTime 1).val = f ∧ ∀ t, BoundaryFixed (a.atTime t).val := by
  let H (t : I) : Ball E ≃ₜ Ball E :=
    { toFun := fun x => ⟨_,shrink_mem f hb t x⟩
      invFun := fun x => ⟨_,shrink_mem f.symm (boundary_symm f hb) t x⟩
      left_inv := fun x => Subtype.ext (shrink_leftInverse f hb t x.val)
      right_inv := fun x => Subtype.ext (shrink_leftInverse f.symm (boundary_symm f hb) t x.val)
      continuous_toFun := ((shrink_continuous f).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((shrink_continuous f.symm).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _ }
  let a : Geometry.Family (⊤ : Subgroup (Ball E ≃ₜ Ball E)) :=
    { atTime := fun t => ⟨H t,Subgroup.mem_top _⟩
      forward := ((shrink_continuous f).comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _
      backward := ((shrink_continuous f.symm).comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _ }
  refine ⟨a,?_,?_,fun t x hx => Subtype.ext (shrink_boundary f hb t _ hx)⟩
  · apply Subtype.ext
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    change shrink f 0 x.val = x.val
    simp [shrink]
  · apply Homeomorph.ext
    intro x
    apply Subtype.ext
    change shrink f 1 x.val = (f x).val
    simpa using (shrink_nonzero f one_ne_zero x.val).trans (by simp [extend_inside])

end EmbeddedSurfaces.LabelDisk
