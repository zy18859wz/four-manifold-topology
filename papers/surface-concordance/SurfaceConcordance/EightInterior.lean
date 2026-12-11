import SurfaceConcordance.Theorem61
import SurfaceConcordance.AsphericalInputs
noncomputable section
namespace SurfaceConcordance.Geometric
open Set SmoothInterior
open scoped Manifold ContDiff
variable {H W : Type*} [TopologicalSpace H] [TopologicalSpace W]
    (J : ModelWithCorners ℝ (Euc 4) H) [ChartedSpace H W] [IsManifold J ∞ W]
    [T2Space W] [SecondCountableTopology W]

theorem interior_contractible_cover (h : HasContractibleCover W) :
    HasContractibleCover (space J W) := by
  obtain ⟨E,top,p,hp,sur,ce⟩ := h
  letI := top
  letI := ce
  let U := J.interior W
  obtain ⟨D⟩ := External.collar_push J (∅ : Set W) isCompact_empty (empty_subset _)
  obtain ⟨r,left,right⟩ := (D.lift p hp).equivalence
  let e : ContinuousMap.HomotopyEquiv (Interior.pre U p) E := ⟨_,r,left,right⟩
  exact ⟨Interior.pre U p,inferInstance,Interior.proj U p,hp.restrictPreimage U,
    Set.restrictPreimage_surjective _ sur,e.contractibleSpace⟩

end SurfaceConcordance.Geometric
