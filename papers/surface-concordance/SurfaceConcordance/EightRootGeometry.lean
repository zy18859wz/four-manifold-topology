import SurfaceConcordance.EightRootAlgebra
import SurfaceConcordance.SquareRoot
import SurfaceConcordance.Theorem11

/-! Direct applications to the actual double-circle obstruction and to the
specified homotopy. No presentation of any particular pair of examples
is assumed as a theorem. -/
noncomputable section
namespace SurfaceConcordance
open Manifold Set Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem surfaceImage_eq_bot {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [SimplyConnectedSpace S] (f : C(S,X)) (v : S) {x : X} (b : Path x (f v)) :
    surfaceImage f v b = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨a,rfl⟩
  rw [Subsingleton.elim a 1,map_one]
  exact Subgroup.one_mem _

/-- For a simply connected source the coordinate of an order-two element is
exactly its double coset, with the subgroup and whisker used by the track. -/
theorem sphere_coordinates {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [SimplyConnectedSpace S] (f : C(S,X)) (v : S) {x : X} (b : Path x (f v)) :
    ∃ e : {a : FundamentalGroup X x // orderOf a = 2} ≃ Coordinate (surfaceImage f v b),
      ∀ a, (e a).val = label (surfaceImage f v b) a.val := by
  rw [surfaceImage_eq_bot]
  exact ⟨twoLabelEquiv,twoLabelEquiv_apply⟩

namespace Geometric
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [ConnectedSpace S] [ConnectedSpace X] {f g : C(S,X)}
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (v : S) {x : X} (b : Path x (f v))

theorem simplyConnected_q_zero [SimplyConnectedSpace S] [IsMulTorsionFree (FundamentalGroup X x)]
    (H : f.Homotopy g) :
    continuousQ (prescribedTrack H) ef.isEmbedding.injective eg.isEmbedding.injective
      ef.contMDiff eg.contMDiff v b = 0 := by
  refine q_zero_of_squareRootClosed ef eg v b ?_ H
  rw [surfaceImage_eq_bot]
  exact squareRootClosed_bot

variable [CompactSpace X] (oS : OrientedAtlas 2 S) (oX : OrientedAtlas 4 X)
include ef eg oS oX

/-- Corollary 3.4 with the criterion discharged, simultaneously for every
prescribed homotopy and every allowed interval. -/
theorem corollary_3_4 (closed : SquareRootClosed (surfaceImage f v b)) :
    ∀ (H : f.Homotopy g) (U : Set ℝ), IsOpen U → U.OrdConnected → 0 ∈ U →
      ∃ D : ProductDeformation H, ∀ r t z, (D.family (r,t,z)).2 ∈ U :=
  corollary34_of_criterion ef eg v b oS oX closed (fun H => productCriterion_proved oS oX ef eg H v b)

/-- In the splitting of π₁ as ℤ² × ℤ², the image is the second direct summand.
This is the group calculation used for the tori of Lin and Wu. -/
theorem lin_wu_product (split : FundamentalGroup X x ≃* LatticeTwo × LatticeTwo)
    (image : ∀ a, a ∈ surfaceImage f v b ↔ (split a).1 = 1) :
    ∀ (H : f.Homotopy g) (U : Set ℝ), IsOpen U → U.OrdConnected → 0 ∈ U →
      ∃ D : ProductDeformation H, ∀ r t z, (D.family (r,t,z)).2 ∈ U := by
  obtain ⟨_,_,closed⟩ := split_root _ split image
  exact corollary_3_4 ef eg v b oS oX closed

end Geometric
end SurfaceConcordance
