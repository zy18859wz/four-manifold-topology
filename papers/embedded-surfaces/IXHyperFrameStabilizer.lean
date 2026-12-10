import IXHyperFrames

/-! Stabilizers of a concrete ordered frame in hyperbolic space, directly from distances. -/
noncomputable section
open Set Function Topology Matrix
open scoped MatrixGroups ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius.Frames
open private ext_height from IXHyperMobius
abbrev MetricMap (u : Upper ≃ₜ Upper) := ∀ p q,coshDistance (u p) (u q)=coshDistance p q
private def rad (p : Upper) := (p.val 0)^2+(p.val 1)^2+(p.val 2)^2

private theorem axis_dist (p : Upper) (r : ℝ) (pos : 0<r) :
    coshDistance p (point 0 r pos) = (rad p+r^2)/(2*p.val 2*r) := by
  simp only [coshDistance,Fin.sum_univ_three,point_x,point_y,point_z,Complex.zero_re,Complex.zero_im,sub_zero,rad]
  field_simp [p.property.ne',pos.ne']; ring

theorem height_rad {u : Upper ≃ₜ Upper} (dist : MetricMap u) (uO : u origin=origin)
    (uT : u top=top) (p : Upper) : (u p).val 2=p.val 2 ∧ rad (u p)=rad p := by
  have fromO:=dist p origin
  have fromT:=dist p top
  rw [uO] at fromO
  rw [uT] at fromT
  simp only [origin,top,axis_dist,one_pow,mul_one] at fromO fromT
  field_simp [p.property.ne',(u p).property.ne'] at fromO fromT
  have height : (u p).val 2=p.val 2 := by linarith
  rw [height] at fromO
  exact ⟨height,by nlinarith only [fromO,p.property,mul_pos (p.property) (show 0<(1:ℝ) by norm_num)]⟩

private theorem equal_xy_sq {u : Upper ≃ₜ Upper} (dist : MetricMap u) (uO : u origin=origin)
    (uT : u top=top) (p : Upper) : Complex.normSq (horizontal (u p))=Complex.normSq (horizontal p) := by
  obtain ⟨h,r⟩:=height_rad dist uO uT p
  simp only [rad,h] at r
  change (u p).val 0*(u p).val 0+(u p).val 1*(u p).val 1=_
  change _=p.val 0*p.val 0+p.val 1*p.val 1
  linarith only [r]

private theorem standard_dist (p : Upper) (z : ℂ) : coshDistance p (point z 1 one_pos) =
    (rad p+1 + Complex.normSq z - 2*(p.val 0*z.re+p.val 1*z.im))/(2*p.val 2) := by
  simp only [coshDistance,Fin.sum_univ_three,point_x,point_y,point_z,rad,Complex.normSq_apply,mul_one]
  field_simp [p.property.ne']; ring

private theorem dot_fixed {u : Upper ≃ₜ Upper} (dist : MetricMap u) (uO : u origin=origin)
    (uT : u top=top) (z : ℂ) (fix : u (point z 1 one_pos)=point z 1 one_pos) (p : Upper) :
    (u p).val 0*z.re+(u p).val 1*z.im=p.val 0*z.re+p.val 1*z.im := by
  obtain ⟨h,r⟩:=height_rad dist uO uT p
  have e:=dist p (point z 1 one_pos)
  rw [fix,standard_dist,standard_dist,h,r] at e
  have e':=(div_left_inj₀ (mul_ne_zero (by norm_num) p.property.ne')).1 e
  linarith only [e']

private theorem fixed4 {u : Upper ≃ₜ Upper} (dist : MetricMap u) (uO : u origin=origin)
    (uT : u top=top) (uE : u east=east) (uN : u north=north) : u=1 := by
  apply Homeomorph.ext
  intro p
  apply ext_height _ (height_rad dist uO uT p).1
  apply Complex.ext
  · change (u p).val 0=p.val 0
    simpa using dot_fixed dist uO uT 1 uE p
  · change (u p).val 1=p.val 1
    simpa using dot_fixed dist uO uT Complex.I uN p

private theorem reflect_origin : reflection origin=origin := by apply ext_height <;> simp [origin]
private theorem reflect_top : reflection top=top := by apply ext_height <;> simp [top]
private theorem reflect_east : reflection east=east := by apply ext_height <;> simp [east]

theorem fixed3 {u : Upper ≃ₜ Upper} (dist : MetricMap u) (uO : u origin=origin)
    (uT : u top=top) (uE : u east=east) : u=1 ∨ u=reflection := by
  have x : (u north).val 0=0 := by simpa [north,point_x] using dot_fixed dist uO uT 1 uE north
  have y : ((u north).val 1)^2=1 := by
    have h:=equal_xy_sq dist uO uT north
    rw [show horizontal north=Complex.I from rfl,Complex.normSq_I] at h
    change (u north).val 0*(u north).val 0 + (u north).val 1*(u north).val 1=1 at h
    simpa [x,pow_two] using h
  have h:= (height_rad dist uO uT north).1
  rcases sq_eq_one_iff.mp y with pos|neg
  · refine Or.inl (fixed4 dist uO uT uE (ext_height ?_ h))
    exact Complex.ext x pos
  · have ffix : (reflection*u) north=north := ext_height (Complex.ext x (by change -(u north).val 1=1; rw [neg,neg_neg])) h
    have eqn := fixed4 (u:=reflection*u) (fun p q=>(reflection_distance (u p) (u q)).trans (dist p q))
      ((congrArg reflection uO).trans reflect_origin) ((congrArg reflection uT).trans reflect_top)
      ((congrArg reflection uE).trans reflect_east) ffix
    right
    have self : reflection⁻¹=reflection := rfl
    rw [←self]; exact eq_inv_of_mul_eq_one_right eqn

private def spin (a : ℂ) (unit : Complex.normSq a=1) : SL :=
  ⟨!![a,0;0,conj a],by rw [Matrix.det_fin_two_of]; simp [Complex.mul_conj,unit]⟩

private theorem spin_formula (a : ℂ) (unit : Complex.normSq a=1) (p : Upper) :
    horizontal (slAction (spin a unit) p)=a^2*horizontal p ∧
    (slAction (spin a unit) p).val 2=p.val 2 := by
  change horizontal (applyMatrix _ p)=_ ∧ (applyMatrix _ p).val 2=_
  have den : denominator (spin a unit) p=1 := by
    change Complex.normSq (0*horizontal p+conj a)+Complex.normSq 0*_ = 1
    simp [unit]
  have num : numerator (spin a unit) p=a^2*horizontal p := by
    change (a*horizontal p+0)*conj (0*horizontal p+conj a)+a*conj 0*_=_
    simp; ring
  simp [apply_xy,apply_height,den,num]

theorem rotate_east {u : Upper ≃ₜ Upper} (dist : MetricMap u) (uO : u origin=origin) (uT : u top=top) :
    ∃ k:SL, slAction k origin=origin ∧ slAction k top=top ∧ slAction k east=u east := by
  let z:= horizontal (u east)
  let a:=z ^ ((2:ℂ)⁻¹)
  have aa : a^2=z := Complex.cpow_nat_inv_pow z (by decide : (2:ℕ)≠0)
  have unit : Complex.normSq a=1 := by
    have h:=equal_xy_sq dist uO uT east
    change Complex.normSq z=Complex.normSq 1 at h
    rw [←aa,map_pow,map_one] at h
    rcases sq_eq_one_iff.mp h with hp|hn
    · exact hp
    · linarith [Complex.normSq_nonneg a]
  refine ⟨spin a unit,ext_height ?_ (spin_formula _ _ _).2,ext_height ?_ (spin_formula _ _ _).2,
    ext_height ?_ ((spin_formula a unit east).2.trans (height_rad dist uO uT east).1.symm)⟩
  · simp [(spin_formula ..).1,origin]
  · simp [(spin_formula ..).1,top]
  · rw [(spin_formula ..).1,show horizontal east=1 from rfl,mul_one,aa]
end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius.Frames
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius.Frames.fixed3
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius.Frames.rotate_east
