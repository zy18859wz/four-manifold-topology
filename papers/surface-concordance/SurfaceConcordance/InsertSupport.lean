import SurfaceConcordance.PiAction
import SurfaceConcordance.Tracks

noncomputable section
namespace SurfaceConcordance.Sphere
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}

abbrev Box := Fin 3 → I

/-- The spatial map is the original surface except on the interior of
an embedded closed cube in the interior of the source cylinder. -/
def Supported (B : Track f f) : Prop :=
  ∃ e : C(Box,S × I), Topology.IsEmbedding e ∧
    (∀ z, (e z).2 ≠ 0 ∧ (e z).2 ≠ 1) ∧
    ∀ u, u ∉ e '' (Cube.boundary (Fin 3))ᶜ → (B.map u).1 = f u.1

end SurfaceConcordance.Sphere
