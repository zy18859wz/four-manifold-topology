import TauCeti.AlgebraicTopology.Singular.Sphere
import EmbeddedSurfaces.Geometry.Statements

/-! Integral homological orientation of the standard sphere from the
Mayer–Vietoris generator for its ordered Euclidean coordinate basis. -/
noncomputable section
open CategoryTheory TauCeti
namespace EmbeddedSurfaces.Geometry

/-- The top-dimensional reduced isomorphism built from the ordered
Euclidean basis, transported to ordinary positive-degree singular homology. -/
def standardSphereOrientation (n : ℕ) : Orientation (n+1) (StandardSphere (n+1)) := by
  let R := ModuleCat.of ℤ ℤ
  let b := EuclideanSpace.basisFun (Fin ((n+1)+1)) ℝ
  let e := (reducedSingularHomologySphereIso R b).symm ≪≫
    (reducedSingularHomologySuccIso R n).app (TopCat.of (StandardSphere (n+1)))
  exact e.toLinearEquiv

def fourSphereOrientation : Orientation 4 (StandardSphere 4) :=
  standardSphereOrientation 3

end EmbeddedSurfaces.Geometry
#print axioms EmbeddedSurfaces.Geometry.fourSphereOrientation
