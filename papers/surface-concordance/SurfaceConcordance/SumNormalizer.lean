import SurfaceConcordance.FreeMalnormal
import SurfaceConcordance.ProductSubgroup
import SurfaceConcordance.Heil

/-! The two formulas of Section 7.2 in the actual group of a sum.
The homomorphism j identifies the old group. Its codomain is the full
ambient group. None of the new groups is required to be torsion-free. -/
noncomputable section
namespace SurfaceConcordance
open Topology Geometric
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Subgroup
namespace Sum
universe u
variable {G K Γ : Type*} [Group G] [Group K] [Group Γ]

theorem transport_normalizer (L : Subgroup G) (j : G →* Γ)
    (inj : Function.Injective j)
    (bound : normalizer (L.map j : Set Γ) ≤ j.range) :
    normalizer (L.map j : Set Γ) = (normalizer (L : Set G)).map j ∧
    centralizer (L.map j : Set Γ) = (centralizer (L : Set G)).map j := by
  have back (x : G) : j x ∈ L.map j ↔ x ∈ L := by
    constructor
    · rintro ⟨y,hy,e⟩
      rwa [← inj e]
    · exact fun hx => ⟨x,hx,rfl⟩
  constructor
  · ext u
    constructor
    · intro hu
      obtain ⟨a,rfl⟩ := bound hu
      refine ⟨a,mem_normalizer_iff.mpr fun h => ?_,rfl⟩
      have eq := mem_normalizer_iff.mp hu (j h)
      change j h ∈ L.map j ↔ j a * j h * (j a)⁻¹ ∈ L.map j at eq
      rwa [← map_inv,← map_mul,← map_mul,back,back] at eq
    · rintro ⟨a,ha,rfl⟩
      apply mem_normalizer_iff.mpr
      intro h
      constructor
      · rintro ⟨b,hb,rfl⟩
        exact ⟨_,(mem_normalizer_iff.mp ha b).mp hb,by rw [map_mul,map_mul,map_inv]⟩
      · rintro ⟨b,hb,eq⟩
        refine ⟨_,(mem_normalizer_iff''.mp ha b).mp hb,?_⟩
        rw [map_mul,map_mul,map_inv,eq]
        group
  · ext u
    constructor
    · intro hu
      obtain ⟨a,rfl⟩ := bound (centralizer_le_normalizer _ hu)
      refine ⟨a,mem_centralizer_iff.mpr fun b hb => inj ?_,rfl⟩
      rw [map_mul,map_mul]
      exact mem_centralizer_iff.mp hu _ ((back b).mpr hb)
    · rintro ⟨a,ha,rfl⟩
      apply mem_centralizer_iff.mpr
      rintro _ ⟨b,hb,rfl⟩
      rw [← map_mul,← map_mul,mem_centralizer_iff.mp ha b hb]

variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z] [T2Space Z]
    {w : W} {z : Z} {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    [∀ i, T2Space (P i)] {p : ∀ i, P i} {Old : Subgroup (FundamentalGroup W w)}
    (D : Decomposition W w Z z P p Old)

include D in
theorem Decomposition.surface_formulas (H : Subgroup G) (hH : normalizer (H : Set G) = H)
    (j : G × K →* FundamentalGroup W w) (inj : Function.Injective j) (im : j.range = Old)
    (nt : (H.prod (⊥ : Subgroup K)).map j ≠ ⊥) :
    normalizer ((H.prod (⊥ : Subgroup K)).map j : Set (FundamentalGroup W w)) =
      (H.prod (⊤ : Subgroup K)).map j ∧
    centralizer ((H.prod (⊥ : Subgroup K)).map j : Set (FundamentalGroup W w)) =
      (((center H).map H.subtype).prod (⊤ : Subgroup K)).map j := by
  have le : (H.prod (⊥ : Subgroup K)).map j ≤ j.range := by
    rintro _ ⟨a,_,ha⟩
    exact ⟨a,ha⟩
  have b := D.normalizer_le _ (le.trans im.le) nt
  have e := transport_normalizer _ j inj (b.trans im.symm.le)
  rwa [ProductSubgroup.normalizer_prod_one,ProductSubgroup.centralizer_prod_one,
    ProductSubgroup.centralizer_eq_image_center _ hH,hH] at e

end Sum
end SurfaceConcordance
