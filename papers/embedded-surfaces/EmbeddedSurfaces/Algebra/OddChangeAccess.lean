import EmbeddedSurfaces.Algebra.OddDoublePresentation

/-! Changing the path to the second boundary subgroup in a two-page surface
HNN presentation. Both page inclusions stay fixed, and the stable loop
acquires the two page whiskers with opposite signs. -/
noncomputable section
namespace EmbeddedSurfaces.OddDouble
variable {U : Type*} [Group U] (C W V : Subgroup U) (c : U)
variable (h : ∀ w∈W, MulAut.conj c w∈V)

def accessMap : Surface C W →* Surface C V :=
  fromPages C W (upper C V) (lower C V)
    ((upper C V c)⁻¹ * stableLoop C V * lower C V c)
    (preferred_relation C V) (by
      intro w
      have e := other_relation C V ⟨MulAut.conj c (w:U),h _ w.property⟩
      change upper C V (c * (w:U) * c⁻¹)=stableLoop C V * lower C V (c * (w:U) * c⁻¹) * (stableLoop C V)⁻¹ at e
      rw [MulAut.conj_apply]
      simp only [map_mul,map_inv] at e
      calc
        upper C V (w:U) = (upper C V c)⁻¹ *
          (upper C V c * upper C V (w:U) * (upper C V c)⁻¹) * upper C V c := by group
        _ = _ := by rw [e]; group)

@[simp] theorem access_upper (x : U) : accessMap C W V c h (upper C W x)=upper C V x :=
  fromPages_upper .. 
@[simp] theorem access_lower (x : U) : accessMap C W V c h (lower C W x)=lower C V x :=
  fromPages_lower ..
@[simp] theorem access_stable : accessMap C W V c h (stableLoop C W)=
    (upper C V c)⁻¹ * stableLoop C V * lower C V c := fromPages_letter ..

variable (k : ∀ v∈V, MulAut.conj c⁻¹ v∈W)

def changeAccess : Surface C W ≃* Surface C V := by
  let f := accessMap C W V c h
  let g := accessMap C V W c⁻¹ k
  have gf : g.comp f=MonoidHom.id _ := by
    apply pages_ext C W
    · intro x
      exact (congrArg (accessMap C V W c⁻¹ k) (access_upper C W V c h x)).trans (access_upper C V W c⁻¹ k x)
    · intro x
      exact (congrArg (accessMap C V W c⁻¹ k) (access_lower C W V c h x)).trans (access_lower C V W c⁻¹ k x)
    · change accessMap C V W c⁻¹ k (accessMap C W V c h (stableLoop C W))=stableLoop C W
      rw [access_stable C W V c h,map_mul,map_mul,map_inv,access_upper C V W c⁻¹ k,access_stable C V W c⁻¹ k,access_lower C V W c⁻¹ k]
      simp only [map_inv]; group
  have fg : f.comp g=MonoidHom.id _ := by
    apply pages_ext C V
    · intro x
      exact (congrArg (accessMap C W V c h) (access_upper C V W c⁻¹ k x)).trans (access_upper C W V c h x)
    · intro x
      exact (congrArg (accessMap C W V c h) (access_lower C V W c⁻¹ k x)).trans (access_lower C W V c h x)
    · change accessMap C W V c h (accessMap C V W c⁻¹ k (stableLoop C V))=stableLoop C V
      rw [access_stable C V W c⁻¹ k,map_mul,map_mul,map_inv,access_upper C W V c h,access_stable C W V c h,access_lower C W V c h]
      simp only [map_inv]; group
  exact { f with invFun := g, left_inv := DFunLike.congr_fun gf, right_inv := DFunLike.congr_fun fg }

end EmbeddedSurfaces.OddDouble
#print axioms EmbeddedSurfaces.OddDouble.changeAccess
