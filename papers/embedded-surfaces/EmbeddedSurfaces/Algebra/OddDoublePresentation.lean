import EmbeddedSurfaces.Algebra.OddDouble

/-! The two vertex and stable-letter universal mapping property of the
surface HNN extension, written for subgroups of the common page group. -/
noncomputable section
namespace EmbeddedSurfaces.OddDouble
open Amalgam DoubleEmbedding
variable {U G : Type*} [Group U] [Group G] (C W : Subgroup U)

abbrev upper : U →* Surface C W := HNNExtension.of.comp (left C.subtype C.subtype)
abbrev lower : U →* Surface C W := HNNExtension.of.comp (right C.subtype C.subtype)
abbrev stableLoop : Surface C W := HNNExtension.t

theorem preferred_relation (x : C) : upper C W x=lower C W x :=
  congrArg HNNExtension.of (edge_identification _ _ x)

private theorem glued (w : W) :
    (gluing C W ⟨right C.subtype C.subtype w, ⟨w,w.property,rfl⟩⟩ :
      Double C)=left C.subtype C.subtype w := by
  exact gluing_right C W w

theorem other_relation (w : W) : upper C W w=MulAut.conj (stableLoop C W) (lower C W w) := by
  have h := HNNExtension.t_mul_of (φ := gluing C W)
    (⟨right C.subtype C.subtype w,⟨w,w.property,rfl⟩⟩ : W.map (right C.subtype C.subtype))
  rw [glued] at h
  change _=HNNExtension.t * HNNExtension.of _ * HNNExtension.t⁻¹
  rw [h,mul_inv_cancel_right]
  rfl

def fromPages (u v : U →* G) (t : G) (hC : ∀ x : C, u x=v x)
    (hW : ∀ x : W, u x=MulAut.conj t (v x)) : Surface C W →* G := by
  let f := Amalgam.lift C.subtype C.subtype u v (MonoidHom.ext hC)
  apply HNNExtension.lift f t
  intro a
  obtain ⟨w,hw,he⟩ := a.property
  let w' : W := ⟨w,hw⟩
  have e : a = ⟨right C.subtype C.subtype w',⟨w,hw,rfl⟩⟩ := Subtype.ext he.symm
  rw [e,glued]
  change t * f (right C.subtype C.subtype w) = f (left C.subtype C.subtype w) * t
  simp only [f,lift_right,lift_left]
  have H := hW w'
  change u w = t * v w * t⁻¹ at H
  rw [H]; group

variable (u v : U →* G) (t : G) (hC : ∀ x : C, u x=v x)
  (hW : ∀ x : W, u x=MulAut.conj t (v x))

@[simp] theorem fromPages_upper (x : U) :
    fromPages C W u v t hC hW (upper C W x)=u x := by simp [fromPages,upper]
@[simp] theorem fromPages_lower (x : U) :
    fromPages C W u v t hC hW (lower C W x)=v x := by simp [fromPages,lower]
@[simp] theorem fromPages_letter : fromPages C W u v t hC hW (stableLoop C W)=t := by simp [fromPages,stableLoop]

theorem pages_ext {a b : Surface C W →* G} (hu : ∀ x, a (upper C W x)=b (upper C W x))
    (hv : ∀ x, a (lower C W x)=b (lower C W x))
    (ht : a (stableLoop C W)=b (stableLoop C W)) : a=b := by
  apply HNNExtension.hom_ext _ ht
  apply Monoid.PushoutI.hom_ext_nonempty
  intro i
  cases i with
  | false => exact MonoidHom.ext hu
  | true => exact MonoidHom.ext hv

end EmbeddedSurfaces.OddDouble
#print axioms EmbeddedSurfaces.OddDouble.fromPages
