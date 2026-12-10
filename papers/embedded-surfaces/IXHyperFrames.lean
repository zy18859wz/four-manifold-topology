import IXHyperIsometries

/-! The explicit Poincaré group acts transitively on ordered pairs of the same
fixed positive hyperbolic distance. The SU₂ rotation is constructed from two scalars. -/
noncomputable section
open Function Set Matrix
open scoped MatrixGroups ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius
namespace Frames
open private ext_height from IXHyperMobius

def point (z : ℂ) (t : ℝ) (h : 0<t) : Upper := ⟨![z.re,z.im,t],h⟩
def origin := point 0 1 one_pos
def top := point 0 2 (by norm_num)
def east := point 1 1 one_pos
def north := point Complex.I 1 one_pos
@[simp] theorem point_xy (z : ℂ) (t : ℝ) (h : 0<t) : horizontal (point z t h)=z := rfl
@[simp] theorem point_z (z : ℂ) (t : ℝ) (h : 0<t) : (point z t h).val 2=t := rfl
theorem point_x (z : ℂ) (t : ℝ) (h : 0<t) : (point z t h).val 0=z.re := rfl
theorem point_y (z : ℂ) (t : ℝ) (h : 0<t) : (point z t h).val 1=z.im := rfl

private def affine (t : ℝ) (nt : t≠0) (z : ℂ) : SL :=
  ⟨!![(t:ℂ),z/(t:ℂ);0,(t:ℂ)⁻¹],by
    rw [det_fin_two_of]; simp [nt]⟩

theorem move_origin (p : Upper) : ∃ a : SL, slAction a origin=p := by
  let t:=Real.sqrt (p.val 2)
  have pos : 0<t := Real.sqrt_pos.mpr p.property
  have sq : t^2=p.val 2 := Real.sq_sqrt p.property.le
  let a:=affine t pos.ne' (horizontal p)
  have den : denominator a origin = (t^2)⁻¹ := by
    change Complex.normSq ((0:ℂ)*0+(t:ℂ)⁻¹)+Complex.normSq 0*(1:ℝ)^2=_
    simp [Complex.normSq_ofReal,pow_two]
  have num : numerator a origin=(horizontal p)/(t:ℂ)^2 := by
    change (((t:ℂ)*0+horizontal p/t)*conj ((0:ℂ)*0+(t:ℂ)⁻¹)+(t:ℂ)*conj 0*1^2)=_
    simp; ring
  refine ⟨a,ext_height ?_ ?_⟩
  · change horizontal (applyMatrix a origin)=_
    rw [apply_xy,den,num,Complex.ofReal_inv,Complex.ofReal_pow]
    field_simp [show (t:ℂ)≠0 by exact_mod_cast pos.ne']
  · change (applyMatrix a origin).val 2=_
    rw [apply_height,den]; change 1/(t^2)⁻¹=p.val 2
    simpa using sq

private def unitary (a : ℝ) (b : ℂ) (unit : a^2+Complex.normSq b=1) : SL :=
  ⟨!![(a:ℂ),b;-conj b,(a:ℂ)],by
    rw [det_fin_two_of]
    have e:=congrArg (fun r : ℝ=>(r:ℂ)) unit
    push_cast at e
    rw [←Complex.mul_conj] at e
    linear_combination e⟩

private theorem unitary_den (a : ℝ) (b : ℂ) (unit : a^2+Complex.normSq b=1) (t : ℝ) (pos : 0<t) :
    denominator (unitary a b unit) (point 0 t pos) = a^2+Complex.normSq b*t^2 := by
  change Complex.normSq (-conj b*0+(a:ℂ))+Complex.normSq (-conj b)*t^2=_
  simp [Complex.normSq_ofReal,pow_two]

private theorem unitary_num (a : ℝ) (b : ℂ) (unit : a^2+Complex.normSq b=1) (t : ℝ) (pos : 0<t) :
    numerator (unitary a b unit) (point 0 t pos)=(a:ℂ)*b*(1-(t:ℂ)^2) := by
  change ((a:ℂ)*0+b)*conj (-conj b*0+(a:ℂ))+(a:ℂ)*conj (-conj b)*(t:ℂ)^2=_
  simp; ring

private theorem unitary_origin (a : ℝ) (b : ℂ) (unit : a^2+Complex.normSq b=1) :
    slAction (unitary a b unit) origin=origin := by
  change applyMatrix _ (point 0 1 _) = (point 0 1 _)
  apply ext_height <;> simp [apply_xy,apply_height,unitary_den,unitary_num,unit]

/-- A rotation fixing the origin takes the upper axial point to every point on its
hyperbolic sphere. -/
theorem rotate_top (p : Upper) (dist : coshDistance p origin=coshDistance top origin) :
    ∃ a : SL,slAction a origin=origin ∧ slAction a top=p := by
  let h:=p.val 2
  let z:=horizontal p
  have hp : 0<h := p.property
  have norm : Complex.normSq z + h^2+1 = 5*h/2 := by
    simp only [coshDistance,Fin.sum_univ_three,origin,top,point_x,point_y,point_z,Complex.zero_re,
      Complex.zero_im,sub_zero] at dist
    change p.val 0 * p.val 0+p.val 1*p.val 1+h^2+1=5*h/2
    change 1+((p.val 0)^2+(p.val 1)^2+(h-1)^2)/(2*h*1)=_ at dist
    field_simp [hp.ne'] at dist
    linarith only [show 2*(p.val 0*p.val 0+p.val 1*p.val 1+h^2+1)-5*h=0 by linear_combination dist]
  let A:=(4-2/h)/3
  have lo : 1/2 ≤ h := by
    by_contra! low
    have neg:=mul_pos (sub_pos.mpr low) (sub_pos.mpr (show h<2 by linarith))
    nlinarith [Complex.normSq_nonneg z]
  have nonneg : 0≤A := by
    dsimp [A]; apply div_nonneg _ (by norm_num); rw [sub_nonneg,div_le_iff₀ hp]; linarith
  let a:=Real.sqrt A
  have aa : a^2=A := Real.sq_sqrt nonneg
  have relation : 9*h^2*A*(1-A)=4*Complex.normSq z := by
    dsimp [A]; field_simp [hp.ne']; nlinarith only [norm]
  by_cases na:a=0
  · have Az : A=0 := by simpa [na] using aa.symm
    have hz : Complex.normSq z=0 := by rw [Az] at relation; linarith
    have zz : z=0 := Complex.normSq_eq_zero.mp hz
    have hval : h=1/2 := by
      dsimp [A] at Az
      field_simp [hp.ne'] at Az
      linarith
    have unit : (0:ℝ)^2+Complex.normSq (1:ℂ)=1 := by norm_num
    refine ⟨unitary 0 1 unit,unitary_origin _ _ _,ext_height ?_ ?_⟩
    · change horizontal (applyMatrix _ (point 0 2 _))=z
      rw [apply_xy,unitary_num,zz]; simp
    · change (applyMatrix _ (point 0 2 _)).val 2=h
      rw [apply_height,unitary_den,point_z,hval]; norm_num
  · let b : ℂ:=(-2*z)/(3*(h:ℂ)*a)
    have nc : (a:ℂ)≠0 := by exact_mod_cast na
    have nh : (h:ℂ)≠0 := by exact_mod_cast hp.ne'
    have bb : Complex.normSq b=1-A := by
      dsimp [b]
      simp only [map_div₀,map_mul,Complex.normSq_ofReal,Complex.normSq_neg,Complex.normSq_ofNat]
      field_simp [hp.ne',na]
      rw [aa]; linarith only [relation]
    have unit : a^2+Complex.normSq b=1 := by rw [aa,bb]; ring
    have den : a^2+Complex.normSq b*2^2=2/h := by rw [aa,bb]; dsimp [A]; ring
    refine ⟨unitary a b unit,unitary_origin _ _ _,ext_height ?_ ?_⟩
    · change horizontal (applyMatrix _ (point 0 2 _))=z
      rw [apply_xy,unitary_den,unitary_num,den,Complex.ofReal_div]
      dsimp [b]
      push_cast
      field_simp [nh,nc]; ring
    · change (applyMatrix _ (point 0 2 _)).val 2=h
      rw [apply_height,unitary_den,point_z,den]; field_simp
end Frames
end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius.Frames.rotate_top
