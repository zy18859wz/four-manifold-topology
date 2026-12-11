import SurfaceConcordance.EightRootGeometry
import SurfaceConcordance.SevenBallSimple

/-! The round sphere specialization and transport of the subgroup criterion
along a free homotopy. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open CategoryTheory Set Manifold Exterior Band.Family GraphBuild.Stabilize
open scoped Manifold ContDiff
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    {f g : C(S,X)} (v : S)

/-- No arbitrary identification of the two based groups is required.
The isomorphism is conjugation along the actual basepoint trace. -/
theorem squareRoot_of_homotopy (H : f.Homotopy g)
    (root : SquareRootClosed (surfaceImage f v (Path.refl (f v)))) :
    SquareRootClosed (surfaceImage g v (Path.refl (g v))) := by
  let i : FundamentalGroupoid.mk (f v) ≅ FundamentalGroupoid.mk (g v) :=
    (Groupoid.isoEquivHom ..).symm (FundamentalGroupoid.fromPath ⟦H.evalAt v⟧)
  let e := i.conj
  have step (a : FundamentalGroup S v) :
      e (FundamentalGroup.map f v a) = FundamentalGroup.map g v a := by
    apply End.ext
    have step : (FundamentalGroup.map f v a).asHom ≫ i.hom =
        i.hom ≫ (FundamentalGroup.map g v a).asHom := conjugate_eval v H a
    change i.inv ≫ (FundamentalGroup.map f v a).asHom ≫ i.hom = _
    rw [step,← Category.assoc,i.inv_hom_id,Category.id_comp]
  have image : surfaceImage g v (Path.refl (g v)) =
      (surfaceImage f v (Path.refl (f v))).map e.toMonoidHom := by
    unfold surfaceImage
    rw [map_at_refl,map_at_refl]
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨_,⟨a,rfl⟩,step a⟩
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨a,(step a).symm⟩
  rw [image]
  exact root.map_of_bijective e.toMonoidHom e.bijective
end

section
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 4) ∞ X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] {f g : C(Round,X)}
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (v : Round) {x : X} (b : Path x (f v))

attribute [local instance] round_connected

omit [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [T2Space X]
  [SecondCountableTopology X] [ConnectedSpace X] in
theorem round_coordinates :
    surfaceImage f v b = ⊥ ∧
    ∃ e : {a : FundamentalGroup X x // orderOf a = 2} ≃ Coordinate (surfaceImage f v b),
      ∀ a, (e a).val = label (surfaceImage f v b) a.val := by
  let _ := round_simple
  exact ⟨surfaceImage_eq_bot _ _ _,sphere_coordinates _ _ _⟩

/-- Here the track itself may fail to preserve the time coordinate. -/
theorem round_track_q_zero [IsMulTorsionFree (FundamentalGroup X x)] (A : Track f g) :
    continuousQ A ef.isEmbedding.injective eg.isEmbedding.injective
      ef.contMDiff eg.contMDiff v b = 0 := by
  refine vector_eq_zero_of_squareRootClosed _ ?_ _
  rw [(round_coordinates v b).1]
  exact squareRootClosed_bot

theorem round_q_zero [IsMulTorsionFree (FundamentalGroup X x)]
    (H : f.Homotopy g) :
    continuousQ (prescribedTrack H) ef.isEmbedding.injective eg.isEmbedding.injective
      ef.contMDiff eg.contMDiff v b = 0 := by
  let _ := round_simple
  exact simplyConnected_q_zero ef eg v b H

include ef eg b in
theorem round_product [CompactSpace X] (oX : OrientedAtlas 4 X)
    [IsMulTorsionFree (FundamentalGroup X x)] :
    ∀ (H : f.Homotopy g) (U : Set ℝ), IsOpen U → U.OrdConnected → 0 ∈ U →
      ∃ D : ProductDeformation H, ∀ r t z, (D.family (r,t,z)).2 ∈ U := by
  let _ := round_simple
  obtain ⟨o⟩ := External.round_positive_atlas
  apply corollary_3_4 ef eg v b o oX
  rw [surfaceImage_eq_bot]
  exact squareRootClosed_bot
end

end SurfaceConcordance.Geometric
