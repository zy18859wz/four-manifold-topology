import SurfaceConcordance.GraphSixAnnuli
import SurfaceConcordance.SevenWidth

/-! An embedded closed thickening in the first copy of the thickened
surface, with the full attaching face and both end incidences specified. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def WideAnn (a : C(Ann,Q)) (T : Set N) : Prop :=
  ∃ D : C(Ann × Width,Q), IsClosedEmbedding D ∧
    (∀ z, D (z,zeroW) = a z) ∧
    (∀ u w, D ((0,u),w) = topAnn (crossW w,u)) ∧
    (∀ z w, (D (z,w)).2 = 1 ↔ z.1 = 0) ∧
    (∀ z w, includeQ (D (z,w)) ∈ T ↔ z.1 = 1)

end SurfaceConcordance.GraphBuild.Cyclic
