import EmbeddedSurfaces.Algebra.HNNMarkedInsertion

/-! Changing the access path to the negative peripheral of an HNN cut.
The positive peripheral and every element of the cut group stay fixed.
The new stable letter represents a prescribed left multiple of the old one. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.HNNLongitude.BankChange
variable {R : Type*} [Group R] (c : Cut R) (a : R)

private def conjPowers (x : R) : Subgroup.zpowers x ≃* Subgroup.zpowers (MulAut.conj a x) :=
  ((Subgroup.zpowers x).equivMapOfInjective (MulAut.conj a).toMonoidHom (MulAut.conj a).injective).trans
    (MulEquiv.subgroupCongr (MonoidHom.map_zpowers _ _))

def cut : Cut R where
  plus := c.plus
  minus := MulAut.conj a c.minus
  glue := c.glue.trans (conjPowers a c.minus)
  orientation := congrArg (MulAut.conj a) c.orientation

private theorem glue (x : Subgroup.zpowers c.plus) :
    ((cut c a).glue x : R)=a*(c.glue x : R)*a⁻¹ := rfl

private def back : (cut c a).extension →* c.extension :=
  HNNExtension.lift HNNExtension.of (HNNExtension.of a*HNNExtension.t) (by
    intro x
    change HNNExtension.of a * HNNExtension.t * HNNExtension.of (x:R)=
      (HNNExtension.of (((cut c a).glue x):R) : c.extension) * (HNNExtension.of a * HNNExtension.t)
    rw [mul_assoc,HNNExtension.t_mul_of,glue,map_mul,map_mul,map_inv]; simp [mul_assoc])

private def forth : c.extension →* (cut c a).extension :=
  HNNExtension.lift HNNExtension.of ((HNNExtension.of a)⁻¹*HNNExtension.t) (by
    intro x
    change (HNNExtension.of a)⁻¹ * HNNExtension.t * HNNExtension.of (x:R)=
      (HNNExtension.of (c.glue x:R) : (cut c a).extension) * ((HNNExtension.of a)⁻¹ * HNNExtension.t)
    rw [mul_assoc,HNNExtension.t_mul_of (φ:=(cut c a).glue) x,glue,map_mul,map_mul,map_inv]; simp [mul_assoc])

private theorem back_vertex (v : R) : back c a (HNNExtension.of v)=HNNExtension.of v :=
  HNNExtension.lift_of .. 
private theorem forth_vertex (v : R) : forth c a (HNNExtension.of v)=HNNExtension.of v :=
  HNNExtension.lift_of .. 
private theorem back_letter : back c a HNNExtension.t=HNNExtension.of a*HNNExtension.t :=
  HNNExtension.lift_t ..
private theorem forth_letter : forth c a HNNExtension.t=(HNNExtension.of a)⁻¹*HNNExtension.t :=
  HNNExtension.lift_t ..

/-- The equivalence from the new marking to the original sends t' to of(a)t. -/
def marking : (cut c a).extension ≃* c.extension where
  toFun := back c a
  invFun := forth c a
  map_mul' := map_mul _
  left_inv x := by
    have h : (forth c a).comp (back c a)=MonoidHom.id _ := by
      apply HNNExtension.hom_ext
      · exact MonoidHom.ext fun v => (congrArg (forth c a) (back_vertex c a v)).trans (forth_vertex c a v)
      · simp [back_letter,forth_letter,forth_vertex]
    exact DFunLike.congr_fun h x
  right_inv x := by
    have h : (back c a).comp (forth c a)=MonoidHom.id _ := by
      apply HNNExtension.hom_ext
      · exact MonoidHom.ext fun v => (congrArg (back c a) (forth_vertex c a v)).trans (back_vertex c a v)
      · simp [back_letter,forth_letter,back_vertex]
    exact DFunLike.congr_fun h x

@[simp] theorem vertex (v : R) : marking c a (HNNExtension.of v)=HNNExtension.of v :=
  back_vertex c a v
@[simp] theorem letter : marking c a HNNExtension.t=HNNExtension.of a*HNNExtension.t :=
  back_letter c a

variable {P G : Type*} [Group P] [Group G] (i : P ≃* c.extension)
def presentation : P ≃* (cut c a).extension := i.trans (marking c a).symm

theorem inclusion : cutInclusion (cut c a) (presentation c a i)=cutInclusion c i := by
  ext x
  exact congrArg i.symm (vertex c a x)

theorem same_curve : curve (cut c a) (presentation c a i)=curve c i :=
  DFunLike.congr_fun (inclusion c a i) c.plus

/-- The negative-to-positive once-crossing word becomes conjugate to the
inverse of the adapted stable letter, with a cut-group conjugating path. -/
theorem follows (u v : R) (x : P)
    (hx : i x=HNNExtension.of u * HNNExtension.t⁻¹ * HNNExtension.of v) :
    x=MulAut.conj (cutInclusion c i u)
      (crossing (cut c (u⁻¹*v⁻¹)) (presentation c (u⁻¹*v⁻¹) i))⁻¹ := by
  let a := u⁻¹*v⁻¹
  have e : i (crossing (cut c a) (presentation c a i))=HNNExtension.of a*HNNExtension.t :=
    (i.apply_symm_apply _).trans (letter c a)
  apply i.injective
  rw [hx,MulAut.conj_apply,map_mul,map_mul,map_inv,map_inv,e]
  change _=i (i.symm (HNNExtension.of u)) * (HNNExtension.of (u⁻¹*v⁻¹)*HNNExtension.t)⁻¹ *
    (i (i.symm (HNNExtension.of u)))⁻¹
  simp [mul_assoc]

/-- Changing the bank access commutes with right insertion of a longitude. -/
theorem insertion (f : c.extension →* G) (z : G) (hz : Commute z (f (HNNExtension.of c.plus))) :
    ∃ h : Commute z ((f.comp (marking c a).toMonoidHom) (HNNExtension.of (cut c a).plus)),
      (insert c f z hz).comp (marking c a).toMonoidHom=
        insert (cut c a) (f.comp (marking c a).toMonoidHom) z h := by
  apply identified_insert (cut c a) (f.comp (marking c a).toMonoidHom)
    ((insert c f z hz).comp (marking c a).toMonoidHom) z
  · intro v; simp
  · simp [mul_assoc]
end EmbeddedSurfaces.HNNLongitude.BankChange
#print axioms EmbeddedSurfaces.HNNLongitude.BankChange.marking
#print axioms EmbeddedSurfaces.HNNLongitude.BankChange.follows
#print axioms EmbeddedSurfaces.HNNLongitude.BankChange.insertion
