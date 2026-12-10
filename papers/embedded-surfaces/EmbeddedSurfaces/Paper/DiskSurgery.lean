import EmbeddedSurfaces.Paper.GeometricSurgery
import EmbeddedSurfaces.Algebra.DiskReduction

namespace EmbeddedSurfaces.Geometry.Rim.Cutoff
open OAI.AlgebraicTopology.VanKampen RimIncidence

variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)

/-- On an actual replacement whose old section parallel bounds in the
complement, only the common meridian occurs in the pushout presentation. -/
noncomputable def diskGroup (h : oldSlope c s = 1) :
    Loops (OpenComplement (c.replaceMap k)) (s.localPoint c).val ≃*
      Amalgam.GroupPushout (DiskReduction.first (oldEdge c s))
        (zpowersHom _ (meridian s.normalCircle 1)) :=
  (surgeryGroup c s).trans (DiskReduction.equivalence _ _ (fun z => by
    rw [old_edge_powers,h]
    simp))

end EmbeddedSurfaces.Geometry.Rim.Cutoff
