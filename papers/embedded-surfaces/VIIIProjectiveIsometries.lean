import VIIIHyperbolicGroupFacts
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Batteries.Tactic.OpenPrivate

/-! Abelian centralizers in torsion-free projective linear holonomy.
No simultaneous lift of a representation to SL₂ is needed. -/
noncomputable section
open Function Set Matrix OAI.AlgebraicTopology.VanKampen
open scoped MatrixGroups
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
open private matrix_commute entries ext_two from VIIIHyperbolicGroupFacts
private abbrev SL₂ := SL(2,ℂ)
private abbrev PSL₂ := PSL(2,ℂ)
private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ
private abbrev proj : SL₂ →* PSL₂ := QuotientGroup.mk' (Subgroup.center SL₂)
private abbrev lin : SL₂ →* M₂ := Matrix.SpecialLinearGroup.coeMonoidHom

private theorem central_sq_of_trace_zero (X : SL₂) (tr : X.val.trace=0) : proj X ^ 2 = 1 := by
  rw [←map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
  refine ⟨-1,by norm_num,?_⟩
  rw [Matrix.trace_fin_two] at tr
  have d := X.property
  rw [det_fin_two] at d
  change Matrix.scalar (Fin 2) (-1:ℂ)=X.val ^ 2
  rw [pow_two]
  apply ext_two <;> simp [Matrix.scalar_apply,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination d - X.val 0 0 * tr
  · linear_combination -X.val 0 1 * tr
  · linear_combination -X.val 1 0 * tr
  · linear_combination d - X.val 1 1 * tr

private theorem lift_commutes (X Y : SL₂) (tr : X.val.trace≠0) (hc : Commute (proj Y) (proj X)) :
    Commute Y X := by
  let C := Y*X*Y⁻¹
  have h : proj C=proj X := by
    change proj (Y*X*Y⁻¹)=proj X
    rw [map_mul,map_mul,map_inv,hc.eq,mul_inv_cancel_right]
  obtain ⟨r,_,z⟩:=Matrix.SpecialLinearGroup.mem_center_iff.mp ((QuotientGroup.eq_iff_div_mem (N:=Subgroup.center SL₂) (x:=C) (y:=X)).mp h)
  have eqn : C.val = r • X.val := by
    calc
      C.val = (C/X).val * X.val := congrArg Subtype.val (div_mul_cancel C X).symm
      _ = r • X.val := by rw [←z,Matrix.scalar_apply,←Matrix.smul_eq_diagonal_mul]
  have teq : C.val.trace = X.val.trace := by
    change (lin (Y*X*Y⁻¹)).trace=_
    simp only [map_mul]
    rw [Matrix.trace_mul_cycle,←map_mul,inv_mul_cancel,map_one,one_mul]
    rfl
  have one : r=1 := by
    rw [eqn,Matrix.trace_smul,smul_eq_mul] at teq
    exact (mul_right_cancel₀ tr (teq.trans (one_mul _).symm))
  have same : C=X := Subtype.ext (by simpa [one] using eqn)
  exact mul_inv_eq_iff_eq_mul.mp same

/-- Every torsion-free subgroup of the complex projective special linear
group in two dimensions has abelian centralizers of nonidentity elements. -/
theorem psl_centralizers {G : Type} [Group G] [IsMulTorsionFree G]
    (ρ : G →* PSL(2,ℂ)) (faith : Injective ρ) (x : G) (nx : x≠1) (y z : G)
    (hy : Commute y x) (hz : Commute z x) : Commute y z := by
  obtain ⟨X,hX⟩:=QuotientGroup.mk'_surjective (Subgroup.center SL₂) (ρ x)
  obtain ⟨Y,hY⟩:=QuotientGroup.mk'_surjective (Subgroup.center SL₂) (ρ y)
  obtain ⟨Z,hZ⟩:=QuotientGroup.mk'_surjective (Subgroup.center SL₂) (ρ z)
  have tr : X.val.trace≠0 := by
    intro h
    apply nx
    apply sq_eq_one.mp
    apply faith
    rw [map_pow,map_one,←hX]
    exact central_sq_of_trace_zero X h
  have yx:=lift_commutes X Y tr (hY.symm ▸ hX.symm ▸ hy.map ρ)
  have zx:=lift_commutes X Z tr (hZ.symm ▸ hX.symm ▸ hz.map ρ)
  have nonscalar : ∃ j,entries X.val j ≠ 0 := by
    by_contra! zero
    have central : X∈Subgroup.center SL₂ := by
      apply Subgroup.mem_center_iff.mpr
      intro T
      exact Subtype.ext ((matrix_commute _ _).mpr (fun i j=>by simp [zero])).eq.symm
    have he:= (QuotientGroup.eq_one_iff X).mpr central
    exact nx (faith (hX.symm.trans (he.trans (map_one ρ).symm)))
  obtain ⟨j,nj⟩:=nonscalar
  have yc:=(matrix_commute X.val Y.val).mp (yx.symm.map lin)
  have zc:=(matrix_commute X.val Z.val).mp (zx.symm.map lin)
  apply (commute_map_iff faith).mp
  rw [←hY,←hZ]
  apply Commute.map (f:=proj)
  change Y*Z=Z*Y
  apply Subtype.ext
  change Y.val*Z.val=Z.val*Y.val
  apply (matrix_commute Y.val Z.val).mpr
  intro i k
  apply mul_left_cancel₀ (mul_ne_zero nj nj)
  calc
    _=(entries X.val j*entries Y.val i)*(entries X.val j*entries Z.val k) := by ring
    _=(entries X.val i*entries Y.val j)*(entries X.val k*entries Z.val j) := by rw [yc j i,zc j k]
    _=(entries X.val k*entries Y.val j)*(entries X.val i*entries Z.val j) := by ring
    _=(entries X.val j*entries Y.val k)*(entries X.val j*entries Z.val i) := by rw [yc j k,zc j i]
    _=_ := by ring

/-- The classical identification Isom⁺(H³) ≅ PSL₂(ℂ), with the actual
upper-half-space distance and orientation on the right. -/
def GeneralIsometryGroup : Prop :=
  ∃ ι : PSL(2,ℂ) →* (Upper ≃ₜ Upper), Injective ι ∧
    range ι = {u | (∀ p q, coshDistance (u p) (u q)=coshDistance p q) ∧ IsPositive u}

/-- A finite-covolume hyperbolic three-dimensional lattice contains
a free group of rank two. -/
def FreeSubgroup : Prop := ∀ (G : Type) [Group G], Lattice G →
  ∃ f : FreeGroup Bool →* G, Injective f

private theorem psl_holonomy {G : Type} [Group G] (A : Lattice G) (isoms : GeneralIsometryGroup) :
    ∃ ρ : G→*PSL(2,ℂ),Injective ρ := by
  obtain ⟨ι,inj,image⟩:=isoms
  have inside (g : G) : A.rho g ∈ range ι := image ▸ ⟨A.isometry g,A.oriented g⟩
  choose p hp using inside
  let ρ : G →* PSL₂ :=
    { toFun := p
      map_one' := inj (by rw [hp,map_one,map_one])
      map_mul' := fun g h=>inj (by rw [map_mul,hp,hp,hp,map_mul]) }
  exact ⟨ρ,fun _ _ e=>A.faithful ((hp _).symm.trans ((congrArg ι e).trans (hp _)))⟩

theorem geometric_group_facts (isoms : GeneralIsometryGroup) (free : FreeSubgroup)
    {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
    (J : Covered o₁ o₃) (h : Hyperbolic J.knot) : HyperbolicGroupFacts J.group := by
  let M:=h.some
  let A:=M.lattice
  let e:=M.based J.base
  letI:=A.torsionFree
  letI:=e.injective.isMulTorsionFree e.toMonoidHom
  obtain ⟨ρ,inj⟩:=psl_holonomy A isoms
  obtain ⟨f,embedding⟩:=free _ A
  refine ⟨inferInstance,psl_centralizers (ρ.comp e.toMonoidHom) (inj.comp e.injective),?_⟩
  intro s
  letI:=s
  letI:=Group.isSolvable_of_surjective (f:=e.toMonoidHom) e.surjective
  exact free_nonsolvable (Group.isSolvable_of_isSolvable_injective (f:=f) embedding)

end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.psl_centralizers
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.geometric_group_facts
