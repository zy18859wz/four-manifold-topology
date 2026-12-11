import SurfaceConcordance.FamilyLocusSpatial
import SurfaceConcordance.FamilyParityChain

/-! Transport actual half-plane charts along a surjective local
homeomorphism. The specified boundary set is transported pointwise. -/
noncomputable section
namespace SurfaceConcordance.FamilyLocus
open FamilyParity Topology

variable {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
  {g : U → V} {b : Set V}

/-- Pull charts, including the prescribed boundary condition, through a local homeomorphism. -/
theorem surface_along (hg : IsLocalHomeomorph g) (h : SurfaceBoundary V b) :
    SurfaceBoundary U (g ⁻¹' b) := by
  intro x
  obtain ⟨e,he,rfl⟩ := hg x
  obtain ⟨t,ht,htb⟩ := h (e x)
  exact ⟨e.trans t,⟨he,ht⟩,fun y hy => htb (e y) hy.2⟩

/-- Descend charts through a surjective local homeomorphism. -/
theorem surface_descend (hg : IsLocalHomeomorph g) (surj : Function.Surjective g)
    (h : SurfaceBoundary U (g ⁻¹' b)) : SurfaceBoundary V b := by
  intro v
  obtain ⟨x,rfl⟩ := surj v
  obtain ⟨e,he,rfl⟩ := hg x
  obtain ⟨t,ht,htb⟩ := h x
  refine ⟨e.symm.trans t,⟨e.map_source he,show e.symm (e x) ∈ t.source by rwa [e.left_inv he]⟩,?_⟩
  intro y hy
  have hy' : e (e.symm y) ∈ b ↔ (t (e.symm y)).2.val = 0 := htb _ hy.2
  rw [e.right_inv hy.1] at hy'
  exact hy'

variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace E] [TopologicalSpace X]
    [PathConnectedSpace E] (p : C(E,X)) (v : E) (A : C(I × M,X × I)) (L : C(I × M,E))
    (hL : ∀ z, p (L z) = (A z).1) (D : Coordinate (pointedSubgroup p v))

def familyBoundary : Set (locus (familyLabel p v A L hL) D) :=
  {u | parameter A u.val = 0 ∨ parameter A u.val = 1}

/-- The charts of the nonidentity ordered parameter locus give half-plane
charts downstairs on the D-quotient, with boundary *exactly* the two ends. -/
theorem family_surface [T2Space M] [LocallyPathConnectedSpace X]
    (hc : IsCoveringMap (p : E → X))
    (hman : SurfaceBoundary (different A L) {z | z.val.1 = 0 ∨ z.val.1 = 1}) :
    SurfaceBoundary (locus (familyLabel p v A L hL) D) (familyBoundary p v A L hL D) := by
  let d := familyLabel p v A L hL
  let e := orderedSelected p v A L hL D hc
  let i : selected p v A L hL D → different A L := Subtype.val
  have hi : IsLocalHomeomorph i :=
    (selected_clopen p v A L hL D hc).isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  apply surface_descend ((covering_restricted d D).isLocalHomeomorph.comp e.isLocalHomeomorph)
    ((surjective_restricted d D).comp e.surjective)
  have hs := surface_along hi hman
  exact hs

end SurfaceConcordance.FamilyLocus
