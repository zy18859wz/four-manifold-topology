import IXHyperHermitian

/-! Metric invariance and projectivization of the actual Poincaré action. -/
noncomputable section
open Set Function Topology Matrix
open scoped MatrixGroups ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius
open private denominator_pos from IXHyperMobius
open private f00 f01 f10 f11 hne form_injective fromPair from IXHyperHermitian

private theorem det_difference (p q : Upper) :
    (form p-form q).det=2*(1-(coshDistance p q:ℂ)) := by
  rw [det_fin_two]
  simp only [Matrix.sub_apply,f00,f01,f10,f11,coshDistance,Fin.sum_univ_three,Complex.ofReal_add,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_ofNat]
  have coord (x : Upper) : horizontal x=(x.val 0 : ℂ)+(x.val 1 : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [horizontal]
  simp only [coord,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  field_simp [hne p,hne q]
  ring_nf
  simp [Complex.I_sq]; ring

theorem sl_distance (a : SL) (p q : Upper) : coshDistance (slAction a p) (slAction a q)=coshDistance p q := by
  have eqn : (form (slAction a p)-form (slAction a q)).det=(form p-form q).det := by
    change (form (applyMatrix a p)-form (applyMatrix a q)).det=_
    rw [form_action,form_action,←Matrix.sub_mul,←Matrix.mul_sub,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,a.property]
    simp
  rw [det_difference,det_difference] at eqn
  exact_mod_cast (show (coshDistance (slAction a p) (slAction a q):ℂ)=coshDistance p q by linear_combination -eqn/2)

private theorem central_trivial (a : SL) (ha : a∈Subgroup.center SL) : slAction a=1 := by
  obtain ⟨r,ord,scalar⟩:=Matrix.SpecialLinearGroup.mem_center_iff.mp ha
  rw [Fintype.card_fin] at ord
  apply Homeomorph.ext
  intro p
  apply form_injective
  change form (applyMatrix a p)=form p
  rw [form_action,←scalar]
  rcases sq_eq_one_iff.mp ord with rfl|rfl
  · simp
  · simp only [map_neg,map_one,Matrix.conjTranspose_neg,Matrix.conjTranspose_one,neg_mul,one_mul,mul_neg,mul_one,neg_neg]

private theorem trivial_central (a : SL) (ha : slAction a=1) : a∈Subgroup.center SL := by
  have fixed (p : Upper) : applyMatrix a p=p := congrArg (fun w : Upper ≃ₜ Upper=>w p) ha
  have den (p : Upper) : denominator a p=1 := by
    have h:=congrArg (fun q : Upper=>q.val 2) (fixed p)
    change p.val 2/denominator a p=p.val 2 at h
    have e := (div_eq_iff (denominator_pos a p).ne').mp h
    exact mul_left_cancel₀ p.property.ne' (e.symm.trans (mul_one _).symm)
  have inP (z : ℂ) (t : ℝ) (ht : 0<t) : horizontal (fromPair z t ht)=z := rfl
  have d1:=den (fromPair 0 1 one_pos)
  have d2:=den (fromPair 0 2 (by norm_num))
  change denominator a (fromPair 0 1 _) = 1 at d1
  change denominator a (fromPair 0 2 _) = 1 at d2
  have zz (z : ℂ) (t : ℝ) (ht : 0<t) : (fromPair z t ht).val 2=t := rfl
  simp only [denominator,inP,zz,mul_zero,zero_add,one_pow,mul_one] at d1 d2
  have c : a 1 0=0 := Complex.normSq_eq_zero.mp (by linarith : Complex.normSq (a 1 0)=0)
  have dn : Complex.normSq (a 1 1)=1 := by simpa [c] using d1
  have nd : a 1 1≠0 := by intro z; simp [z] at dn
  have fixxy (z : ℂ) :
      (a 0 0*z+a 0 1)*conj (a 1 1)=z := by
    let p:=fromPair z 1 one_pos
    have e:=congrArg horizontal (fixed p)
    simp only [apply_xy,den,numerator,c,zero_mul,zero_add,map_zero,mul_zero,add_zero,Complex.ofReal_one,div_one,inP,p] at e
    exact e
  have b : a 0 1=0 := by
    have e:=fixxy 0
    simpa [nd] using e
  have ad : a 0 0=a 1 1 := by
    apply mul_right_cancel₀ (show conj (a 1 1)≠0 from (map_ne_zero _).mpr nd)
    simpa [b,Complex.mul_conj,dn] using fixxy 1
  apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
  refine ⟨a 1 1,?_,?_⟩
  · have h:=a.property
    rw [det_fin_two,ad,b,c] at h
    simpa [pow_two] using h
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply,Matrix.diagonal,ad,b,c]

/-- The actual action of PSL₂(ℂ) on the chosen upper half-space. -/
def pslAction : PSL →* (Upper ≃ₜ Upper) :=
  QuotientGroup.lift (Subgroup.center SL) slAction (fun a ha=>central_trivial a ha)

@[simp] theorem psl_lift (a : SL) : pslAction (proj a)=slAction a := rfl

theorem psl_faithful : Injective pslAction := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  obtain ⟨a,rfl⟩:=QuotientGroup.mk'_surjective (Subgroup.center SL) x
  exact (QuotientGroup.eq_one_iff _).mpr (trivial_central a hx)

theorem psl_distance (a : PSL) (p q : Upper) : coshDistance (pslAction a p) (pslAction a q)=coshDistance p q := by
  obtain ⟨m,rfl⟩:=QuotientGroup.mk'_surjective (Subgroup.center SL) a
  exact sl_distance m p q
end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius.psl_faithful
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Mobius.psl_distance
