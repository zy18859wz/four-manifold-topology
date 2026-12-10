import EmbeddedSurfaces.Algebra.DoubleEmbedding
/-! Factoring the common map of a group double through its image
gives the identical double, including both vertex maps. -/
noncomputable section
namespace EmbeddedSurfaces.DoubleEmbedding
open Amalgam
variable {E G : Type*} [Group E] [Group G] (f : E →* G)

private def intoRange : GroupPushout f f →* Double f.range :=
  lift f f (left _ _) (right _ _) (MonoidHom.ext fun x =>
    edge_identification f.range.subtype f.range.subtype (f.rangeRestrict x))

private def fromRange : Double f.range →* GroupPushout f f :=
  lift _ _ (left f f) (right f f) (MonoidHom.ext fun c => by
    obtain ⟨x,hx⟩ := c.property
    change left f f c.val=right f f c.val
    rw [←hx,edge_identification])

def rangeDouble : GroupPushout f f ≃* Double f.range := by
  let a := intoRange f
  let b := fromRange f
  have ba : b.comp a=MonoidHom.id _ := by
    apply Monoid.PushoutI.hom_ext_nonempty
    intro i
    cases i with
    | false => ext x; change b (a (left f f x))=left f f x; simp [a,b,intoRange,fromRange]
    | true => ext x; change b (a (right f f x))=right f f x; simp [a,b,intoRange,fromRange]
  have ab : a.comp b=MonoidHom.id _ := by
    apply Monoid.PushoutI.hom_ext_nonempty
    intro i
    cases i with
    | false => ext x; change a (b (left _ _ x))=left _ _ x; simp [a,b,intoRange,fromRange]
    | true => ext x; change a (b (right _ _ x))=right _ _ x; simp [a,b,intoRange,fromRange]
  exact {a with invFun := b, left_inv := DFunLike.congr_fun ba, right_inv := DFunLike.congr_fun ab}

@[simp] theorem rangeDouble_left (x : G) : rangeDouble f (left f f x)=left f.range.subtype _ x := by
  simp [rangeDouble,intoRange]
@[simp] theorem rangeDouble_right (x : G) : rangeDouble f (right f f x)=right _ f.range.subtype x := by
  simp [rangeDouble,intoRange]

end EmbeddedSurfaces.DoubleEmbedding
#print axioms EmbeddedSurfaces.DoubleEmbedding.rangeDouble
