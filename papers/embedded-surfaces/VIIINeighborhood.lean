import VIIIExcision

/-! Excision also applies to a non-open embedding whenever its image
contains a neighborhood of the point whose local homology is measured. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory Function Set Topology
namespace EmbeddedSurfaces.Geometry.LocalOrientation
open ChartLocalization
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [T1Space Y] [T1Space Z]

theorem punctureMap_iso_of_interior (i : C(Y,Z)) (hi : IsEmbedding i) (p : Y)
    (hp : i p ∈ interior (range i)) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (punctureMap i hi.injective p) R n) := by
  let W := i ⁻¹' interior (range i)
  let p' : W := ⟨p,hp⟩
  let j := ContinuousMap.subtypeVal W
  have hj : IsOpenEmbedding j := (isOpen_interior.preimage i.continuous).isOpenEmbedding_subtypeVal
  have he : IsEmbedding (i.comp j) := hi.comp hj.isEmbedding
  have hRange : range (i.comp j) = interior (range i) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩; exact x.property
    · intro h
      obtain ⟨a,rfl⟩ := interior_subset h
      exact ⟨⟨a,h⟩,rfl⟩
  have hj' : IsOpenEmbedding (i.comp j) := ⟨he,hRange ▸ isOpen_interior⟩
  let a := punctureMap j hj.injective p'
  let b := punctureMap i hi.injective p
  have eqn : a ≫ b = punctureMap (i.comp j) hj'.injective p' := by ext : 2 <;> rfl
  have : IsIso (TopPair.singularHomologyMap a R n) := punctureMap_iso j hj p' _
  have : IsIso (TopPair.singularHomologyMap a R n ≫ TopPair.singularHomologyMap b R n) := by
    rw [←TopPair.singularHomologyMap_comp,eqn]
    exact punctureMap_iso (i.comp j) hj' p' _
  exact IsIso.of_isIso_comp_left (TopPair.singularHomologyMap a R n)
    (TopPair.singularHomologyMap b R n)

end EmbeddedSurfaces.Geometry.LocalOrientation
#print axioms EmbeddedSurfaces.Geometry.LocalOrientation.punctureMap_iso_of_interior
