import SurfaceConcordance.AsphericalInputs
import SurfaceConcordance.AsphericalReduction
import SurfaceConcordance.MarkedIndeterminacy
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-! Proposition 2.13. Work with the actual cover for the image subgroup and
the preferred lift at the end of the initial base path. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X] [T2Space S] [T2Space X]
  [SecondCountableTopology S] [SecondCountableTopology X] [CompactSpace S]
  [PathConnectedSpace S] [LocallyPathConnectedSpace S] [ConnectedSpace X] {f : C(S,X)}
  {v : S} {x : X} {b : Path x (f v)} (C : SubgroupCover x (surfaceImage f v b))
  (fi : Function.Injective f) (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f)
  (asph : HasContractibleCover X) (g : ℕ) (hg : 1 ≤ g) (genus : HasSurfaceGenus v g)
  (pi : Function.Injective (FundamentalGroup.map f v))

include fi asph hg genus pi in
theorem embedded_representative_of_aspherical
    (A : Track f f) (ha : (EndMark.loopMark f v b C).IsMarked A) :
    ∃ B : Track f f, RelEnds A B ∧ Function.Injective B.map ∧
      (EndMark.loopMark f v b C).IsMarked B := by
  have cases : Subgroup.center (FundamentalGroup S v) = ⊥ ∨ Nonempty (S ≃ₜ TwoTorus) := by
    rcases eq_or_lt_of_le hg with e|lt
    · exact Or.inr (External.closed_surface_torus S v (e.symm ▸ genus))
    · exact Or.inl (External.closed_surface_centerless S v g lt genus)
  let F := C.preferred f v b
  have fs := C.preferred_spec f v b
  have bij : Function.Bijective (FundamentalGroup.map F v) :=
    (preferredLiftFundamentalEquiv C.projection C.covering C.point f v (C.access f v b)
      (C.image_at_mark f v b) F fs.1 fs.2.1 pi).bijective
  exact deform_return_to_embedded C.projection F fs.2.1 v C.covering fi bij cases
    (External.gottlieb_evaluation_injective 2 4 S X asph v f) A ha

include asph hg genus pi in
theorem returningValues_eq_bot_of_aspherical : returningValues C fi sf = ⊥ := by
  refine bot_unique ?_
  rintro w ⟨A,ha,rfl⟩
  obtain ⟨B,h,emb,_⟩ := embedded_representative_of_aspherical C fi asph g hg genus pi A ha
  apply AddSubgroup.mem_bot.mpr
  unfold markedValue
  rw [continuousQLift_relEnds A C.projection C.point C.covering _ _ fi fi sf sf B h,
    continuousQLift_zero_embedded B C.projection C.point C.covering _ _ fi fi sf sf emb,
    map_zero]

include asph hg genus pi in
/-- Proposition 2.13, with R defined as the image of the actual homomorphism
on the fundamental group of the mapping space. -/
theorem indeterminacy_eq_bot_of_aspherical : indeterminacy C fi sf = ⊥ := by
  rw [indeterminacy_eq_returning]
  exact returningValues_eq_bot_of_aspherical C fi sf asph g hg genus pi

include asph hg genus pi in
/-- Smooth-embedding specialization of Proposition 2.13. -/
theorem indeterminacy_eq_bot_of_embedding
    (emb : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) :
    indeterminacy C emb.isEmbedding.injective emb.contMDiff = ⊥ :=
  indeterminacy_eq_bot_of_aspherical C emb.isEmbedding.injective emb.contMDiff asph g hg genus pi

end SurfaceConcordance.Geometric
