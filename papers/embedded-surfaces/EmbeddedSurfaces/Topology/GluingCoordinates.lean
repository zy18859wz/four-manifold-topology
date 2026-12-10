import EmbeddedSurfaces.Topology.TwoOpen

/-! Based gluing with coordinate changes on the three groups of the incidence diagram. -/
noncomputable section
namespace EmbeddedSurfaces.Amalgam
universe u
variable {A B A' B' : Type u} {E E' : Type*} [Group A] [Group B] [Group A'] [Group B']
  [Group E] [Group E'] (l : E →* A) (r : E →* B) (l' : E' →* A') (r' : E' →* B')

/-- Transport the entire pushout diagram, preserving each vertex map. -/
def congrMap (a : A ≃* A') (b : B ≃* B') (e : E ≃* E')
    (hl : ∀ x, a (l x) = l' (e x)) (hr : ∀ x, b (r x) = r' (e x)) :
    GroupPushout l r →* GroupPushout l' r' :=
  lift l r ((left l' r').comp a.toMonoidHom) ((right l' r').comp b.toMonoidHom)
    (MonoidHom.ext fun x => by
      change left l' r' (a (l x)) = right l' r' (b (r x))
      rw [hl,hr,edge_identification])

def diagramEquiv (a : A ≃* A') (b : B ≃* B') (e : E ≃* E')
    (hl : ∀ x, a (l x) = l' (e x)) (hr : ∀ x, b (r x) = r' (e x)) :
    GroupPushout l r ≃* GroupPushout l' r' := by
  let f := congrMap l r l' r' a b e hl hr
  let g := congrMap l' r' l r a.symm b.symm e.symm
    (fun x => by simpa using (congrArg a.symm (hl (e.symm x))).symm)
    (fun x => by simpa using (congrArg b.symm (hr (e.symm x))).symm)
  have gf : g.comp f = MonoidHom.id _ := by
    apply Monoid.PushoutI.hom_ext_nonempty
    intro i
    cases i with
    | false => ext x; change g (f (left l r x)) = left l r x; simp [f,g,congrMap]
    | true => ext x; change g (f (right l r x)) = right l r x; simp [f,g,congrMap]
  have fg : f.comp g = MonoidHom.id _ := by
    apply Monoid.PushoutI.hom_ext_nonempty
    intro i
    cases i with
    | false => ext x; change f (g (left l' r' x)) = left l' r' x; simp [f,g,congrMap]
    | true => ext x; change f (g (right l' r' x)) = right l' r' x; simp [f,g,congrMap]
  exact {f with invFun := g, left_inv := DFunLike.congr_fun gf, right_inv := DFunLike.congr_fun fg}

/-- If the side attaches by a fundamental-group isomorphism, the inclusion
from the other piece is itself a fundamental-group isomorphism. -/
def leftEquivOfRightBijective (hr : Function.Bijective r) : A ≃* GroupPushout l r := by
  let e := MulEquiv.ofBijective r hr
  let g := lift l r (MonoidHom.id A) (l.comp e.symm.toMonoidHom) (by
    ext x; change l x = l (e.symm (e x)); simp)
  have hl : g.comp (left l r) = MonoidHom.id _ := by ext x; simp [g]
  have hg : (left l r).comp g = MonoidHom.id _ := by
    apply Monoid.PushoutI.hom_ext_nonempty
    intro i
    cases i with
    | false => ext x; change left l r (g (left l r x)) = left l r x; simp [g]
    | true =>
      ext x
      change left l r (g (right l r x)) = right l r x
      obtain ⟨y,rfl⟩ := e.surjective x
      simp only [g, lift_right, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
      exact edge_identification l r y
  exact {left l r with invFun := g, left_inv := DFunLike.congr_fun hl, right_inv := DFunLike.congr_fun hg}

end EmbeddedSurfaces.Amalgam

namespace EmbeddedSurfaces.TwoOpen
open OAI.AlgebraicTopology.VanKampen Amalgam
variable {X : Type u} [TopologicalSpace X] (P : StarCover Unit Unit X)

@[simp] theorem pushoutEquiv_left (x : P.CenterGroup) :
    pushoutEquiv P (left _ _ x) = P.fromU x := by
  simp [pushoutEquiv, fromPushout]

@[simp] theorem pushoutEquiv_right (x : P.SideGroup ()) :
    pushoutEquiv P (right _ _ x) = P.fromV () x := by
  simp [pushoutEquiv, fromPushout]

/-- The inclusion of the exterior of the block in the old complement, when
the incidence into the unknotted side is bijective on based loops. -/
def oldInclusion (hr : Function.Bijective (P.right () ())) :
    P.CenterGroup ≃* Loops X P.basepoint :=
  (leftEquivOfRightBijective _ _ hr).trans (pushoutEquiv P)

@[simp] theorem oldInclusion_apply (hr : Function.Bijective (P.right () ())) (x : P.CenterGroup) :
    oldInclusion P hr x = P.fromU x := pushoutEquiv_left P x

variable {A B : Type u} {E : Type*} [Group A] [Group B] [Group E]
variable (l : E →* A) (r : E →* B) (a : P.CenterGroup ≃* A) (b : P.SideGroup () ≃* B)
  (e : P.OverlapGroup () () ≃* E)
  (hl : ∀ x, a (P.left () () x) = l (e x)) (hr : ∀ x, b (P.right () () x) = r (e x))

/-- Presentation derived from the two actual open sets and their overlap. -/
def presentation : Loops X P.basepoint ≃* GroupPushout l r :=
  (pushoutEquiv P).symm.trans (diagramEquiv _ _ l r a b e hl hr)

@[simp] theorem presentation_fromU (x : P.CenterGroup) :
    presentation P l r a b e hl hr (P.fromU x) = left l r (a x) := by
  rw [← pushoutEquiv_left P, presentation, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  simp [diagramEquiv, congrMap]

@[simp] theorem presentation_fromV (x : P.SideGroup ()) :
    presentation P l r a b e hl hr (P.fromV () x) = right l r (b x) := by
  rw [← pushoutEquiv_right P, presentation, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  simp [diagramEquiv, congrMap]
end EmbeddedSurfaces.TwoOpen
