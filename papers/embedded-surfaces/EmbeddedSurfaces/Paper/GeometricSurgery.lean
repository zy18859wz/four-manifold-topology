import EmbeddedSurfaces.Paper.OldIncidence
import EmbeddedSurfaces.Geometry.RimCodimension

/-! The complement presentation uses the actual smooth input surface and arc.
Path connectedness of every space used by van Kampen is proved here. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Rim.Cutoff
open OAI.AlgebraicTopology.VanKampen RimIncidence
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)

def outsideConnected : PathConnectedSpace (c.outside k s.radius) := by
  letI := surfaceComplement_pathConnected F
  letI : PathConnectedSpace ↥(c.outside straightArc s.radius ∩ c.inside straightArc) :=
    connected_of_equiv (s.forStraight.torusModel c)
  exact c.outside_pathConnected k s.radius s.large s.bounded

local instance : PathConnectedSpace (c.outside k s.radius) := outsideConnected c s
local instance : PathConnectedSpace (SliceExterior k) := k.complement_pathConnected

/-- The full two-vertex presentation, derived from product chart and long-arc data.
No group presentation or path-connectedness of complement pieces is an input. -/
def surgeryGroup : Loops (OpenComplement (c.replaceMap k)) (s.localPoint c).val ≃*
    Amalgam.GroupPushout (oldEdge c s) (RimSurgery.knotEdge (meridian s.normalCircle 1)) :=
  geometricPushout c s

end EmbeddedSurfaces.Geometry.Rim.Cutoff
