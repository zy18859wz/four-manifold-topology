import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Direct products in section 7.2. The geometric self-normalization result
for the particular subgroup of the graph-manifold group is separate. -/

namespace SurfaceConcordance.ProductSubgroup
open Subgroup

variable {G K : Type*} [Group G] [Group K]

/-- Each factor can be tested independently for preservation under conjugation. -/
theorem normalizer_prod (H : Subgroup G) (J : Subgroup K) :
    normalizer (H.prod J : Set (G × K)) =
      (normalizer (H : Set G)).prod (normalizer (J : Set K)) := by
  ext ⟨g,k⟩
  rw [mem_prod, mem_normalizer_iff, mem_normalizer_iff, mem_normalizer_iff]
  constructor
  · intro h
    exact ⟨fun x => by simpa [mem_prod] using h (x,1),
      fun y => by simpa [mem_prod] using h (1,y)⟩
  · intro ⟨hg,hk⟩ ⟨x,y⟩
    exact and_congr (hg x) (hk y)

/-- Full ambient centralizers, without a commutativity assumption on the factors. -/
theorem centralizer_prod (H : Subgroup G) (J : Subgroup K) :
    centralizer (H.prod J : Set (G × K)) =
      (centralizer (H : Set G)).prod (centralizer (J : Set K)) := by
  ext ⟨g,k⟩
  rw [mem_prod, mem_centralizer_iff, mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · intro h
    exact ⟨fun x hx => congrArg Prod.fst (h (x,1) ⟨hx,J.one_mem⟩),
      fun y hy => congrArg Prod.snd (h (1,y) ⟨H.one_mem,hy⟩)⟩
  · intro ⟨hg,hk⟩ ⟨x,y⟩ h
    exact Prod.ext (hg x h.1) (hk y h.2)

theorem normalizer_prod_one (H : Subgroup G) :
    normalizer (H.prod (⊥ : Subgroup K) : Set (G × K)) =
      (normalizer (H : Set G)).prod ⊤ := by
  rw [normalizer_prod]
  congr 1
  ext k
  rw [mem_normalizer_iff, iff_true_intro (mem_top _)]
  apply iff_true_intro
  intro x
  change x = 1 ↔ k * x * k⁻¹ = 1
  rw [mul_inv_eq_one]
  exact ⟨fun h => h ▸ mul_one k, fun h => mul_left_cancel (h.trans (mul_one k).symm)⟩

theorem centralizer_prod_one (H : Subgroup G) :
    centralizer (H.prod (⊥ : Subgroup K) : Set (G × K)) =
      (centralizer (H : Set G)).prod ⊤ := by
  rw [centralizer_prod]
  congr 1
  ext k
  simp [mem_centralizer_iff]

/-- For a self-normalizing subgroup the ambient centralizer is its intrinsic center,
mapped along the actual inclusion of H in G. -/
theorem centralizer_eq_image_center (H : Subgroup G) (hH : normalizer (H : Set G) = H) :
    centralizer (H : Set G) = (center H).map H.subtype := by
  ext x
  constructor
  · intro hx
    have hm : x ∈ H := hH ▸ centralizer_le_normalizer (H : Set G) hx
    refine ⟨⟨x,hm⟩, mem_center_iff.mpr (fun y => ?_), rfl⟩
    exact Subtype.ext (mem_centralizer_iff.mp hx y.val y.property)
  · rintro ⟨y,hy,rfl⟩
    exact mem_centralizer_iff.mpr fun x hx => congrArg Subtype.val
      (mem_center_iff.mp hy (⟨x,hx⟩ : H))

/-- The product with the infinite cyclic group used for the circle coordinate in §7.2. -/
theorem circle_factor (H : Subgroup G) (hH : normalizer (H : Set G) = H) :
    normalizer (H.prod (⊥ : Subgroup (Multiplicative ℤ)) : Set (G × Multiplicative ℤ)) = H.prod (⊤ : Subgroup (Multiplicative ℤ)) ∧
    centralizer (H.prod (⊥ : Subgroup (Multiplicative ℤ)) : Set (G × Multiplicative ℤ)) =
      ((center H).map H.subtype).prod (⊤ : Subgroup (Multiplicative ℤ)) := by
  constructor
  · rw [normalizer_prod_one, hH]
  · rw [centralizer_prod_one, centralizer_eq_image_center H hH]

end SurfaceConcordance.ProductSubgroup
