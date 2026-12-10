import MarkedIntervalKernel
noncomputable section
namespace EmbeddedSurfaces.MarkedTreePull
open TauCeti
universe u
variable {G H : Type u} [Group G] [Group H] (T : GTree.{u,u} H) (e : G ≃* H)
def tree : GTree G where
  toSerreGraph := T.toSerreGraph
  isTree := T.isTree
  action := T.action.comp e.toMonoidHom
  action_smul_ne_rev x := T.action_smul_ne_rev (e x)

/-- A marked axial action of the actual group. -/
def Axis (m w : G) : Prop :=
  ∃ T : GTree.{u,u} G, T.IsHyperbolic w ∧ T.translationLength w=2 ∧
    fixingSubgroup G (T.axis w)=Subgroup.zpowers m

theorem pull (m w : G) (hyp : T.IsHyperbolic (e w)) (len : T.translationLength (e w)=2)
    (ker : fixingSubgroup H (T.axis (e w))=Subgroup.zpowers (e m)) : Axis m w := by
  refine ⟨tree T e,hyp,len,?_⟩
  ext x
  change e x∈fixingSubgroup H (T.axis (e w)) ↔ x∈Subgroup.zpowers m
  rw [ker]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,e.injective ((map_zpow e m n).trans hn)⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,(map_zpow e m n).symm⟩
end EmbeddedSurfaces.MarkedTreePull
#print axioms EmbeddedSurfaces.MarkedTreePull.pull
