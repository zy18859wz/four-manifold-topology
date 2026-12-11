import SurfaceConcordance.JetHeight
import SurfaceConcordance.QiaoApply

/-! Theorem 1.1 of the revised manuscript. The starting homotopy is a
parameter of every statement. A single choice of base path is used for q
and for the signed intersection calculation. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Manifold Set Topology
open scoped Manifold ContDiff

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
    (oS : OrientedAtlas 2 S) (oX : OrientedAtlas 4 X) {f g : C(S,X)}
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (H : f.Homotopy g) (base : S) {x : X} (b : Path x (f base))

include oS oX in
/-- Sufficiency for the specified homotopy relative to both endpoint maps. -/
theorem product_isotopy_of_q_zero
    (zero : continuousQ (prescribedTrack H) ef.isEmbedding.injective eg.isEmbedding.injective
      ef.contMDiff eg.contMDiff base b = 0) : Nonempty (ProductDeformation H) := by
  obtain ⟨A,rel,reg,_,triple,h,small,_,hb,ht,imm,transverse,_⟩ :=
    exists_generic_height oS oX ef eg H
  exact product_of_generic_raise oS oX ef eg A base b h small hb ht H rel reg imm transverse triple zero

include oS oX in
/-- Theorem 1.1. The prescribed homotopy at height zero deforms rel ends
to a smooth isotopy exactly when its obstruction vanishes. The entire
deformation can then be taken in each specified open interval about zero. -/
theorem theorem_1_1 :
    (continuousQ (prescribedTrack H) ef.isEmbedding.injective eg.isEmbedding.injective
      ef.contMDiff eg.contMDiff base b = 0 ↔ Nonempty (ProductDeformation H)) ∧
    (continuousQ (prescribedTrack H) ef.isEmbedding.injective eg.isEmbedding.injective
      ef.contMDiff eg.contMDiff base b = 0 →
      ∀ U : Set ℝ, IsOpen U → U.OrdConnected → 0 ∈ U →
        ∃ D : ProductDeformation H, ∀ r t z, (D.family (r,t,z)).2 ∈ U) :=
  (productCriterion_iff_sufficiency oS oX ef eg H base b).mpr
    (product_isotopy_of_q_zero oS oX ef eg H base b)

/-- Discharges the exact proposition registered as the Phase II target. -/
theorem productCriterion_proved : ProductCriterion oS oX ef eg H base b :=
  theorem_1_1 oS oX ef eg H base b

end SurfaceConcordance.Geometric
