import OrderedLocal.SegmentGeometry

/-! Reduced classes of the ordered boundaries, with their normalization in degree zero. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open EmbeddedSurfaces.Geometry EmbeddedSurfaces.Geometry.ChartLocalization TauCeti
set_option backward.isDefEq.respectTransparency false
namespace IndependentOrientation

abbrev boundarySpace (k : ℕ) := TopCat.of (Boundary (k+1))
abbrev reducedH (X : TopCat.{0}) (k : ℕ) := (reducedSingularHomologyFunctor R k).obj X
abbrev reducedInclusion (X : TopCat.{0}) (k : ℕ) := (reducedSingularHomologyι R k).app X

/-- In ordinary zeroth homology the interval boundary is the difference of its two point classes. -/
theorem interval_class :
    boundaryClass 0 = singularHomology₀Section R (X := boundarySpace 0) (endpoint 1) (1 : ℤ)
        - singularHomology₀Section R (X := boundarySpace 0) (endpoint 0) (1 : ℤ) := by
  let X := boundarySpace 0
  let K := chains X
  have h : boundaryCycle 0 = K.cycles₀Iso.inv (boundaryChain 0) := by
    apply K.moduleCat_iCycles_injective
    rw [boundaryCycle_val]
    change _ = K.cycles₀Iso.hom (K.cycles₀Iso.inv _)
    exact (ConcreteCategory.congr_hom K.cycles₀Iso.inv_hom_id (boundaryChain 0)).symm
  rw [boundaryClass, h, boundaryChain_interval, map_sub, map_sub]
  exact congrArg₂ (· - ·) (point_cycle_class (X := X) (endpoint 1))
    (point_cycle_class (X := X) (endpoint 0))

/-- The reduced class lifting the ordered boundary. In degree zero the summand at the
second vertex is defined relative to the first. -/
def reducedBoundaryClass : (k : ℕ) → reducedH (boundarySpace k) k
  | 0 => (reducedSingularHomology₀Iso R (X := boundarySpace 0) (endpoint 0)).inv
      ((Sigma.ι (fun _ : {c : ZerothHomotopy (Boundary 1) // c ≠ .mk (endpoint 0)} ↦ R)
        ⟨.mk (endpoint 1), endpoint_components_ne⟩) (1 : ℤ))
  | k+1 => (reducedSingularHomologySuccIso R k).inv.app (boundarySpace (k+1)) (boundaryClass (k+1))

theorem reducedBoundaryClass_val (k : ℕ) :
    reducedInclusion (boundarySpace k) k (reducedBoundaryClass k) = boundaryClass k := by
  cases k with
  | zero =>
    rw [reducedBoundaryClass, interval_class]
    exact ConcreteCategory.congr_hom (ι_reducedSingularHomology₀Iso_inv_ι
      (X := boundarySpace 0) R (endpoint 0) (endpoint 1) endpoint_components_ne) (1 : ℤ)
  | succ k =>
    change ((reducedSingularHomologySuccIso R k).app _).hom
      (((reducedSingularHomologySuccIso R k).app _).inv _) = _
    exact ConcreteCategory.congr_hom ((reducedSingularHomologySuccIso R k).app _).inv_hom_id _

theorem endpointCoordinate_boundary : endpointCoordinate (reducedBoundaryClass 0) = (1 : ℤ) := by
  change componentCoefficient (X := boundarySpace 0) (endpoint 1)
    (reducedInclusion (boundarySpace 0) 0 (reducedBoundaryClass 0)) = _
  rw [reducedBoundaryClass_val, interval_class, map_sub, ← ModuleCat.comp_apply,
    ← ModuleCat.comp_apply, point_coefficient, point_coefficient]
  simp [Ne.symm endpoint_components_ne]

theorem endpointCoordinate_neg_boundary :
    endpointCoordinate (-reducedBoundaryClass 0) = (-1 : ℤ) := by
  rw [map_neg, endpointCoordinate_boundary]

end IndependentOrientation
