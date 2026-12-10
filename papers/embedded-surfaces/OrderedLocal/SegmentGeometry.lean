import OrderedLocal.Boundary
import OrderedLocal.Endpoints

noncomputable section
open CategoryTheory Convexity
open EmbeddedSurfaces.Geometry EmbeddedSurfaces.Geometry.LocalOrientation
open EmbeddedSurfaces.Geometry.ChartLocalization TauCeti
namespace IndependentOrientation

/-- The endpoints retain the order of the vertices of the segment. -/
abbrev endpoint := intervalVertex

theorem endpoint_exhausts (x : Boundary 1) : x = endpoint 0 ∨ x = endpoint 1 := by
  have hs := x.val.total_of_fintype
  rw [Fin.sum_univ_two] at hs
  obtain ⟨i, hi⟩ := x.property
  fin_cases i
  · change x.val.weights 0 = 0 at hi
    right
    apply Subtype.ext
    apply StdSimplex.weights_inj.mp
    ext j
    fin_cases j <;> simp [intervalVertex, StdSimplex.weights_single] <;> linarith
  · change x.val.weights 1 = 0 at hi
    left
    apply Subtype.ext
    apply StdSimplex.weights_inj.mp
    ext j
    fin_cases j <;> simp [intervalVertex, StdSimplex.weights_single] <;> linarith

theorem endpoint_coordinates :
    coordinate 1 (endpoint 0).val 0 = -(1/2 : ℝ) ∧
      coordinate 1 (endpoint 1).val 0 = 1/2 := by
  norm_num [endpoint, intervalVertex, coordinate, simplexCoordinates, StdSimplex.weights_single, Finsupp.single_apply]

theorem endpoint_components_ne : ZerothHomotopy.mk (endpoint 1) ≠ ZerothHomotopy.mk (endpoint 0) := by
  have : Finite (Boundary 1) := Finite.of_surjective endpoint fun x ↦
    (endpoint_exhausts x).elim (fun h ↦ ⟨0,h.symm⟩) (fun h ↦ ⟨1,h.symm⟩)
  have : DiscreteTopology (Boundary 1) := inferInstance
  intro h
  have he := ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace h
  have hval := congrArg (fun x : Boundary 1 ↦ coordinate 1 x.val 0) he
  linarith [endpoint_coordinates.1, endpoint_coordinates.2]

/-- Evaluation on the component of the positive endpoint is the oriented
augmentation coordinate of the boundary of the segment. -/
def endpointCoordinate :
    (reducedSingularHomologyFunctor R 0).obj (TopCat.of (Boundary 1)) ⟶ R :=
  (reducedSingularHomologyι R 0).app _ ≫ componentCoefficient (X := TopCat.of _) (endpoint 1)

instance : IsIso endpointCoordinate := by
  apply isIso_componentCoefficient (X := TopCat.of (Boundary 1)) (endpoint 0) (endpoint 1)
    endpoint_components_ne
  intro c
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective c
  rcases endpoint_exhausts x with rfl | rfl <;> simp

end IndependentOrientation
