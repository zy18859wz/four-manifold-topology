import EmbeddedSurfaces.Geometry.RimOrientedCapTorus

/-! Identification of the zero section of the capped solid torus. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped OnePoint
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.OrientedCap
variable {k : LongArc} {s : Cutoff k} {T : FramedTube s} (b : Box T)

def origin : Disk := ⟨0,by simp⟩

def core : C(Circle,OnePoint Slice) :=
  ⟨fun z => assemble b (z,origin),(continuous_assemble b).comp (continuous_id.prodMk continuous_const)⟩

private theorem one_le : 1≤b.R := s.large.trans (s.hr.trans b.large).le

private theorem radial_axis (u : ℝ) : radial b.R (u,0) = (b.R ^ 2/u,0) := by
  by_cases h : u=0
  · subst u
    change radial b.R 0 = (b.R ^ 2 / 0,0)
    simp [radial]; rfl
  apply Prod.ext
  · change b.R ^ 2 / ‖(u,(0:ℂ))‖ ^ 2 * u = _
    simp only [Prod.norm_def,norm_zero,Real.norm_eq_abs,max_eq_left (abs_nonneg u),sq_abs]
    field_simp
  · simp [radial]

private theorem pointOnHalf (u : ℝ) (h : |u| ≤ b.R) :
    (∃ z : Circle, axial b z=u ∧ (z:ℂ).im ≤ 0) ∧
    (∃ z : Circle, axial b z=u ∧ 0≤(z:ℂ).im) := by
  let v := u/b.R
  have hv : |v|≤1 := by
    rw [abs_div,abs_of_pos b.positive,div_le_one b.positive]
    exact h
  let t := Real.arccos v
  have ht : Real.cos t=v := Real.cos_arccos (abs_le.mp hv).1 (abs_le.mp hv).2
  have hp : 0≤Real.sin t := by rw [Real.sin_arccos]; positivity
  have axial_pos : b.R * v = u := by dsimp [v]; field_simp [b.positive.ne']
  constructor
  · refine ⟨Circle.exp (-t), ?_, ?_⟩
    · simpa only [axial,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Real.cos_neg,ht] using axial_pos
    · simpa only [Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Real.sin_neg,neg_nonpos] using hp
  · refine ⟨Circle.exp t, ?_, ?_⟩
    · simpa only [axial,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,ht] using axial_pos
    · simpa only [Circle.coe_exp,Complex.exp_ofReal_mul_I_im] using hp

theorem core_lower (z : Circle) (h : (z:ℂ).im≤0) :
    core b z=↑(k.arc (axial b z)) := (on_lower b z origin h).trans (congrArg _ (T.center _))

theorem core_upper (z : Circle) (h : 0≤(z:ℂ).im) :
    core b z = pole b.R (axial b z,0) := by
  change assemble b (z,origin)=_
  rw [on_upper b z origin h]
  simp [origin]

theorem core_range :
    range (core b) = insert (∞ : OnePoint Slice) ((↑) '' range k.arc) := by
  have bound (z : Circle) : |axial b z| ≤ b.R := by
    rw [axial,abs_mul,abs_of_pos b.positive]
    exact mul_le_of_le_one_right b.positive.le (by simpa using Complex.abs_re_le_norm (z:ℂ))
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    by_cases low : (z:ℂ).im≤0
    · rw [core_lower b z low]
      exact Or.inr ⟨_,⟨_,rfl⟩,rfl⟩
    rw [core_upper b z (le_of_not_ge low)]
    by_cases hz : axial b z=0
    · simp [hz,pole]
    have hne : (axial b z,(0:ℂ)) ≠ 0 := fun h => hz (congrArg Prod.fst h)
    rw [pole,if_neg hne,radial_axis]
    have big : b.R≤|b.R^2/axial b z| := by
      rw [abs_div,abs_of_nonneg (sq_nonneg _),le_div_iff₀ (abs_pos.mpr hz),sq]
      exact mul_le_mul_of_nonneg_left (bound z) b.positive.le
    exact Or.inr ⟨_,⟨_,k.straightOutside _ ((one_le b).trans big)⟩,rfl⟩
  · rintro (rfl|⟨x,⟨u,rfl⟩,rfl⟩)
    · obtain ⟨z,e,h⟩ := (pointOnHalf b 0 (by simpa using b.positive.le)).2
      exact ⟨z,by simp [core_upper b z h,e,pole]⟩
    by_cases inside : |u|≤b.R
    · obtain ⟨z,e,h⟩ := (pointOnHalf b u inside).1
      exact ⟨z,by simp [core_lower b z h,e]⟩
    have large : b.R < |u| := lt_of_not_ge inside
    have nz : u≠0 := abs_pos.mp (b.positive.trans large)
    let v := b.R^2/u
    have nv : v≠0 := div_ne_zero (pow_ne_zero _ b.positive.ne') nz
    have hv : |v|≤b.R := by
      rw [abs_div,abs_of_nonneg (sq_nonneg _),div_le_iff₀ (abs_pos.mpr nz),sq]
      exact mul_le_mul_of_nonneg_left large.le b.positive.le
    obtain ⟨z,e,h⟩ := (pointOnHalf b v hv).2
    refine ⟨z,?_⟩
    rw [core_upper b z h,e,pole,if_neg (show (v,(0:ℂ)) ≠ 0 from fun he => nv (congrArg Prod.fst he)),radial_axis,
      k.straightOutside _ ((one_le b).trans large.le)]
    congr 2
    dsimp [v]
    field_simp [b.positive.ne']

/-- Inverse stereographic projection extended at the actual puncture point. -/
def ambient (p : StandardSphere 3) (J : Euclid 3 ≃L[ℝ] Slice) : OnePoint Slice ≃ₜ StandardSphere 3 := by
  let a := puncture p J
  apply OnePoint.equivOfIsEmbeddingOfRangeEq p a.symm (a.symm.isOpenEmbedding (puncture_target p J)).isEmbedding
  have h := a.symm.image_source_eq_target
  simpa [a] using h

/-- The capped parametrized core has precisely the original closed knot as its image. -/
theorem classical_range (K : ClassicalKnot) (p : StandardSphere 1)
    (L : Euclid 1 ≃L[ℝ] ℝ) (J : Euclid 3 ≃L[ℝ] Slice)
    (presented : range k.arc=range (puncturedKnot K p L J)) :
    range (ambient (K.val p) J ∘ core b) = range K.val := by
  let A := ambient (K.val p) J
  rw [range_comp,core_range, image_insert_eq]
  change insert (K.val p) (A '' ((↑) '' range k.arc)) = range K.val
  rw [presented]
  ext x
  constructor
  · rintro (rfl|⟨q,⟨y,hy,rfl⟩,rfl⟩)
    · exact ⟨p,rfl⟩
    · exact (punctured_range K p L J y).mp hy
  · intro hx
    by_cases same : x=K.val p
    · exact Or.inl same
    apply Or.inr
    let a := puncture (K.val p) J
    have inv : a.symm (a x)=x := a.left_inv (by simpa [a] using same)
    refine ⟨↑(a x),⟨a x,(punctured_range K p L J (a x)).mpr ?_,rfl⟩,inv⟩
    rwa [show (puncture (K.val p) J).symm (a x)=x from inv]

end EmbeddedSurfaces.Geometry.Rim.OrientedCap
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.core_range
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.classical_range
