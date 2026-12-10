import EmbeddedSurfaces.Topology.RimIncidence

/-! The actual boundary side of the untwisted long-arc chart. The shell is the
exterior of a closed coordinate block in the complement of the straight line. -/
noncomputable section
namespace EmbeddedSurfaces.RimShell
open ContinuousMap OAI.AlgebraicTopology.VanKampen RimIncidence
open scoped Topology
abbrev Slice := ℝ × ℂ
abbrev Shell (R : ℝ) := {p : Slice // p.2 ≠ 0 ∧ R < ‖p‖}
abbrev Straight := {p : Slice // p.2 ≠ 0}

/-- Oriented angle in the punctured normal complex plane. -/
def direction (R : ℝ) : C(Shell R, Circle) :=
  ⟨fun p => ⟨‖p.val.2‖⁻¹ • p.val.2, by
      apply mem_sphere_zero_iff_norm.mpr
      simp [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,norm_ne_zero_iff.mpr p.property.1]⟩,
    by apply Continuous.subtype_mk; fun_prop (disch := exact fun (x : Shell R) => norm_ne_zero_iff.mpr x.2.1)⟩

private theorem norm_dir {R : ℝ} (p : Shell R) :
    ‖p.val.2‖ • ((direction R p : Circle) : ℂ) = p.val.2 := by
  change ‖p.val.2‖ • (‖p.val.2‖⁻¹ • p.val.2) = _
  rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr p.property.1),one_smul]

private def point {R : ℝ} (u r : ℝ) (z : Circle) (hp : 0 < r) (ho : R < max |u| r) : Shell R :=
  ⟨(u,r • (z:ℂ)), smul_ne_zero hp.ne' (Circle.coe_ne_zero z), by
    simpa [Prod.norm_def, Real.norm_eq_abs, norm_smul, abs_of_pos hp] using ho⟩

private theorem side_bound {u r R : ℝ} (hu : R < u ∨ R < r) : R < max u r := lt_max_iff.mpr hu

/-- One counterclockwise normal circle in the slice u=0. -/
def core (R d : ℝ) (hd : 0 < d) (hr : R < d) : C(Circle, Shell R) :=
  ⟨fun z => point 0 d z hd (side_bound (.inr hr)), by
    apply Continuous.subtype_mk
    fun_prop⟩

private def middle (R d : ℝ) (hd : 0 < d) (hr : R < d) : C(Shell R, Shell R) :=
  ⟨fun p => point p.val.1 d (direction R p) hd (side_bound (.inr hr)), by
    apply Continuous.subtype_mk
    fun_prop⟩

private def blend (t : unitInterval) (a b : ℝ) : ℝ := (1-t.val)*a+t.val*b

private theorem blend_gt (t : unitInterval) {a b c : ℝ} (ha : c<a) (hb : c<b) :
    c < blend t a b := by
  by_cases h : t.val = 1
  · simpa [blend,h] using hb
  · have hp : 0 < 1-t.val := sub_pos.mpr (lt_of_le_of_ne t.property.2 h)
    have h₁ := mul_pos hp (sub_pos.mpr ha)
    have h₂ := mul_nonneg t.property.1 (sub_nonneg.mpr hb.le)
    unfold blend
    linarith

private def radial (R d : ℝ) (hd : 0 < d) (hr : R < d) :
    (ContinuousMap.id (Shell R)).Homotopy (middle R d hd hr) where
  toFun v :=
    let p := v.2
    let t := v.1
    point p.val.1 (blend t ‖p.val.2‖ d) (direction R p)
      (blend_gt t (norm_pos_iff.mpr p.property.1) hd) (by
        have hp : R < max |p.val.1| ‖p.val.2‖ := p.property.2
        exact side_bound ((lt_max_iff.mp hp).imp_right (fun h => blend_gt t h hr)))
  continuous_toFun := by
    apply Continuous.subtype_mk
    dsimp only [point,blend]
    fun_prop
  map_zero_left p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · simpa [point,blend] using norm_dir p
  map_one_left p := by
    apply Subtype.ext
    simp [point, middle, blend]

private def axial (R d : ℝ) (hd : 0 < d) (hr : R < d) :
    (middle R d hd hr).Homotopy ((core R d hd hr).comp (direction R)) where
  toFun v := point ((1-v.1.val)*v.2.val.1) d (direction R v.2) hd (side_bound (.inr hr))
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  map_zero_left p := by apply Subtype.ext; simp [point,middle]
  map_one_left p := by apply Subtype.ext; simp [point,core]

/-- The displayed positive meridian parametrizes a homotopy equivalence for the
outer shell. This also works in the whole old slice, by taking cutoff zero. -/
def coreEquiv (R d : ℝ) (hd : 0 < d) (hr : R < d) : HomotopyEquiv Circle (Shell R) where
  toFun := core R d hd hr
  invFun := direction R
  left_inv := by
    suffices (direction R).comp (core R d hd hr) = ContinuousMap.id Circle by rw [this]
    ext z
    change ‖d • (z:ℂ)‖⁻¹ • d • (z:ℂ) = _
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hd, smul_smul, hd.ne']
  right_inv := ⟨((radial R d hd hr).trans (axial R d hd hr)).symm⟩

/-- In the straight chart the complement of the line equals the zero shell. -/
def straightEquiv : Shell 0 ≃ₜ Straight where
  toFun p := ⟨p.val,p.2.1⟩
  invFun p := ⟨p.val,p.2,lt_of_lt_of_le (norm_pos_iff.mpr p.2) (le_max_right _ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Inclusion of the outside shell into the old local slice exterior. -/
def intoStraight (R : ℝ) : C(Shell R,Straight) := ⟨fun p => ⟨p.val,p.2.1⟩,by fun_prop⟩

/-- The actual inclusion is an isomorphism on based groups, using a shared
core of positive radius in both spaces. -/
theorem straight_inclusion_bijective (R d : ℝ) (hd : 0 < d) (hr : R < d) (z : Circle) :
    Function.Bijective (onLoops (intoStraight R) (core R d hd hr z)) := by
  let f := loopEquiv (coreEquiv R d hd hr) z
  let g := loopEquiv ((coreEquiv 0 d hd hd).trans straightEquiv.toHomotopyEquiv) z
  apply (Function.Bijective.of_comp_iff _ f.bijective).mp
  have he : (onLoops (intoStraight R) (core R d hd hr z)) ∘ f = g := by
    funext a
    exact (onLoops_comp (core R d hd hr) (intoStraight R) z a).symm
  exact he.symm ▸ g.bijective

end EmbeddedSurfaces.RimShell
