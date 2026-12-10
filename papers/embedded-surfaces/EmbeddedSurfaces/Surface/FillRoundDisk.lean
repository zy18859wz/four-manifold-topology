import EmbeddedSurfaces.Surface.FillSlitPlane

/-! Stereographic projection from one endpoint of the removed meridian arc. -/
noncomputable section
open Set Function Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
namespace SlitSphere
def model (t : ℝ) := {p : Space | p.1^2+p.2.1^2+p.2.2^2=1 ∧
    (2*p.1+t*p.2.1<2 ∨ p.2.2≠0)}
variable {t : ℝ}
private theorem den (p : model t) : 0<1-p.val.1 := by
  have h:=p.property.1
  by_contra! n
  have u : p.val.1=1 := by nlinarith [sq_nonneg p.val.2.1,sq_nonneg p.val.2.2,sq_nonneg (p.val.1-1)]
  rw [u] at h
  have v : p.val.2.1=0 := by nlinarith [sq_nonneg p.val.2.2]
  have w : p.val.2.2=0 := by nlinarith [sq_nonneg p.val.2.1]
  rcases p.property.2 with a|b
  · rw [u,v] at a; linarith
  · exact b w

private def project (ht : 0<t) (p : model t) : SlitPlane.model (2/t) :=
  ⟨(p.val.2.1/(1-p.val.1),p.val.2.2/(1-p.val.1)),by
    rcases p.property.2 with a|b
    · apply Or.inl; apply (div_lt_div_iff₀ (den p) ht).mpr; linarith
    · exact Or.inr (div_ne_zero b (den p).ne')⟩

def normFactor (q : Plane) := 1+q.1^2+q.2^2
private theorem norm_pos (q : Plane) : 0<normFactor q := by unfold normFactor; positivity
private def unproject (ht : 0<t) (q : SlitPlane.model (2/t)) : model t :=
  let d:=normFactor q.val
  ⟨((d-2)/d,2*q.val.1/d,2*q.val.2/d),by
    constructor
    · dsimp only; field_simp [show d≠0 from (norm_pos q.val).ne']; dsimp [d,normFactor]; ring
    · rcases q.property with u|v
      · left; have hu:=(lt_div_iff₀ ht).mp u
        change 2*((d-2)/d)+t*(2*q.val.1/d)<2
        field_simp [show 0<d from norm_pos _]; linarith
      · right; exact div_ne_zero (mul_ne_zero (by norm_num) v) (norm_pos _).ne'⟩

private theorem norm_project (ht : 0<t) (p : model t) :
    normFactor (project ht p).val=2/(1-p.val.1) := by
  change 1+(p.val.2.1/(1-p.val.1))^2+(p.val.2.2/(1-p.val.1))^2=_
  field_simp [(den p).ne']
  linear_combination p.property.1

def equivalence (ht : 0<t) : model t ≃ₜ SlitPlane.model (2/t) where
  toFun := project ht
  invFun := unproject ht
  left_inv p := by
    apply Subtype.ext
    change ((normFactor (project ht p).val-2)/normFactor (project ht p).val,
      2*(p.val.2.1/(1-p.val.1))/normFactor (project ht p).val,
      2*(p.val.2.2/(1-p.val.1))/normFactor (project ht p).val)=p.val
    rw [norm_project]
    apply Prod.ext
    · dsimp; field_simp [(den p).ne']; ring
    · apply Prod.ext <;> dsimp <;> field_simp [(den p).ne']
  right_inv q := by
    apply Subtype.ext
    let d:=normFactor q.val
    have hd : d≠0 := (norm_pos q.val).ne'
    have e : 1-(d-2)/d=2/d := by field_simp; ring
    change ((2*q.val.1/d)/(1-(d-2)/d),(2*q.val.2/d)/(1-(d-2)/d))=q.val
    rw [e]; apply Prod.ext <;> dsimp <;> field_simp [(norm_pos q.val).ne']
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((show Continuous (fun p : model t => p.val.2.1) by fun_prop).div (by fun_prop)
      (fun p => (den p).ne')).prodMk ((show Continuous (fun p : model t => p.val.2.2) by fun_prop).div (by fun_prop)
      (fun p => (den p).ne'))
  continuous_invFun := by
    apply Continuous.subtype_mk
    have d : Continuous (fun q : SlitPlane.model (2/t) => normFactor q.val) := by unfold normFactor; fun_prop
    exact ((d.sub continuous_const).div d (fun q => (norm_pos _).ne')).prodMk
      (((show Continuous (fun q : SlitPlane.model (2/t) => 2*q.val.1) by fun_prop).div d (fun q => (norm_pos _).ne')).prodMk
       ((show Continuous (fun q : SlitPlane.model (2/t) => 2*q.val.2) by fun_prop).div d (fun q => (norm_pos _).ne')))

def ordinate (g : ℕ) := Real.sqrt ((radius g)^2-4)
private theorem ord_pos (g : ℕ) : 0<ordinate g := by
  apply Real.sqrt_pos.mpr
  have h : 3≤radius g := by unfold radius; linarith [Nat.cast_nonneg (α:=ℝ) g]
  nlinarith [sq_nonneg (radius g-3)]
private theorem ord_sq (g : ℕ) : (ordinate g)^2=(radius g)^2-4 := Real.sq_sqrt (Real.sqrt_pos.mp (ord_pos g)).le

private def rotate (g : ℕ) (p : roundSlit g) : model (ordinate g) :=
  let R:=radius g
  let T:=ordinate g
  ⟨((2*p.val.1+T*p.val.2.2)/R^2, (T*p.val.1-2*p.val.2.2)/R^2, p.val.2.1/R),by
    have r : R≠0 := (radius_pos g).ne'
    have sq : T^2=R^2-4 := ord_sq g
    have h:=p.property.1
    change p.val.1^2+p.val.2.1^2+p.val.2.2^2=R^2 at h
    constructor
    · change ((2*p.val.1+T*p.val.2.2)/R^2)^2+((T*p.val.1-2*p.val.2.2)/R^2)^2+(p.val.2.1/R)^2=1
      field_simp
      linear_combination R^2*h+(p.val.1^2+p.val.2.2^2)*sq
    · rcases p.property.2 with l|u
      · left
        change 2*((2*p.val.1+T*p.val.2.2)/R^2)+T*((T*p.val.1-2*p.val.2.2)/R^2)<2
        rw [←mul_div_assoc,←mul_div_assoc,←add_div,div_lt_iff₀ (sq_pos_of_ne_zero r)]
        nlinarith [congrArg (fun a : ℝ => a*p.val.1) sq,mul_pos (sq_pos_of_ne_zero r) (sub_pos.mpr l)]
      · exact Or.inr (div_ne_zero u r)⟩

private def unrotate (g : ℕ) (p : model (ordinate g)) : roundSlit g :=
  let R:=radius g
  let T:=ordinate g
  ⟨(2*p.val.1+T*p.val.2.1,R*p.val.2.2,T*p.val.1-2*p.val.2.1),by
    constructor
    · have sq : T^2=R^2-4 := ord_sq g
      change (2*p.val.1+T*p.val.2.1)^2+(R*p.val.2.2)^2+(T*p.val.1-2*p.val.2.1)^2=R^2
      linear_combination R^2*p.property.1+(p.val.1^2+p.val.2.1^2)*sq
    · exact p.property.2.imp id (fun h => mul_ne_zero (radius_pos g).ne' h)⟩

def rotation (g : ℕ) : roundSlit g ≃ₜ model (ordinate g) where
  toFun := rotate g
  invFun := unrotate g
  left_inv p := by
    apply Subtype.ext; have h:=(radius_pos g).ne'; have k:=ord_sq g
    apply Prod.ext
    · change 2*((2*p.val.1+_ *p.val.2.2)/_ ^2)+_ *((_*p.val.1-2*p.val.2.2)/_ ^2)=_
      field_simp [h]; linear_combination p.val.1*k
    · apply Prod.ext
      · change radius g*(p.val.2.1/radius g)=_; field_simp [h]
      · change ordinate g*((2*p.val.1+_*p.val.2.2)/_ ^2)-2*((_*p.val.1-2*p.val.2.2)/_ ^2)=_
        field_simp [h]; linear_combination p.val.2.2*k
  right_inv p := by
    apply Subtype.ext; have h:=(radius_pos g).ne'; have k:=ord_sq g
    apply Prod.ext
    · change (2*(2*p.val.1+_*p.val.2.1)+_ *(_*p.val.1-2*p.val.2.1))/_ ^2=_
      field_simp [h]; linear_combination p.val.1*k
    · apply Prod.ext
      · change (_*(2*p.val.1+_*p.val.2.1)-2*(_*p.val.1-2*p.val.2.1))/_ ^2=_
        field_simp [h]; linear_combination p.val.2.1*k
      · change (radius g*p.val.2.2)/radius g=_; field_simp [h]
  continuous_toFun := by apply Continuous.subtype_mk; apply Continuous.prodMk <;> first | apply Continuous.prodMk <;> fun_prop | fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

end SlitSphere

/-- The complement of the 2g actual circles is a single open disk. -/
def complementPlane {g : ℕ} (hg : 0<g) : complement g ≃ₜ Plane :=
  (Straighten.equivalence hg).trans ((SlitSphere.rotation g).trans
    ((SlitSphere.equivalence (SlitSphere.ord_pos g)).trans (SlitPlane.equivalence _)))

end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.complementPlane
