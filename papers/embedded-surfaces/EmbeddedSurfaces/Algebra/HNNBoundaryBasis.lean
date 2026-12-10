import EmbeddedSurfaces.Algebra.HNNLongitude

/-! A simultaneous marked basis of the cut vertex determines the comparison
of entire HNN presentations. The boundary signs and the letter are preserved. -/
noncomputable section
namespace EmbeddedSurfaces.HNNLongitude
namespace BoundaryBasis
variable {V W : Type*} [Group V] [Group W] (c : Cut V) (d : Cut W)

private theorem power (c₀ : Cut V) (n : ℤ) :
    (c₀.glue ((⟨c₀.plus,Subgroup.mem_zpowers _⟩ : Subgroup.zpowers c₀.plus)^n) : V)=c₀.minus^n := by
  rw [map_zpow,Subgroup.coe_zpow,c₀.orientation]

def map (e : V →* W) (p : e c.plus=d.plus) (m : e c.minus=d.minus) : c.extension →* d.extension :=
  HNNExtension.lift (HNNExtension.of.comp e) HNNExtension.t (by
    rintro ⟨v,n,hn⟩
    subst v
    let a : Subgroup.zpowers d.plus := ⟨d.plus,Subgroup.mem_zpowers _⟩
    have rel := HNNExtension.t_mul_of (φ:=d.glue) (a^n)
    change HNNExtension.t*HNNExtension.of (d.plus^n)=HNNExtension.of ((d.glue (a^n)):W)*HNNExtension.t at rel
    rw [power] at rel
    change HNNExtension.t*HNNExtension.of (e (c.plus^n))=
      HNNExtension.of (e ((c.glue ((⟨c.plus,Subgroup.mem_zpowers _⟩ : Subgroup.zpowers c.plus)^n)):V))*HNNExtension.t
    rw [power,map_zpow e c.plus,map_zpow e c.minus,p,m]
    exact rel)

@[simp] theorem on_vertex (e : V →* W) (p m) (x : V) : map c d e p m (HNNExtension.of x)=HNNExtension.of (e x) :=
  HNNExtension.lift_of ..
@[simp] theorem on_letter (e : V →* W) (p m) : map c d e p m HNNExtension.t=HNNExtension.t :=
  HNNExtension.lift_t ..

def equivalence (e : V ≃* W) (p : e c.plus=d.plus) (m : e c.minus=d.minus) : c.extension ≃* d.extension := by
  let f := map c d e.toMonoidHom p m
  let b := map d c e.symm.toMonoidHom (e.symm_apply_eq.mpr p.symm) (e.symm_apply_eq.mpr m.symm)
  have left : b.comp f=MonoidHom.id _ := by
    apply HNNExtension.hom_ext
    · exact MonoidHom.ext fun v => by simp [b,f]
    · simp [b,f]
  have right : f.comp b=MonoidHom.id _ := by
    apply HNNExtension.hom_ext
    · exact MonoidHom.ext fun v => by simp [b,f]
    · simp [b,f]
  exact { f with invFun := b, left_inv := fun x => DFunLike.congr_fun left x,
                              right_inv := fun x => DFunLike.congr_fun right x }

variable (e : V ≃* W) (p : e c.plus=d.plus) (m : e c.minus=d.minus)
theorem vertex (x : V) : equivalence c d e p m (HNNExtension.of x)=HNNExtension.of (e x) :=
  on_vertex c d e.toMonoidHom p m x
theorem letter : equivalence c d e p m HNNExtension.t=HNNExtension.t :=
  on_letter c d e.toMonoidHom p m
end BoundaryBasis
end EmbeddedSurfaces.HNNLongitude
#print axioms EmbeddedSurfaces.HNNLongitude.BoundaryBasis.equivalence
