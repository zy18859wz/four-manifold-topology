import IXClassicalBase
import IXClassicalSupply
import IXSignedMeridiansSupply

/-! The two unchanged geometric targets under explicit surface, manifold and
classical knot theorems. The same indexed family supplies every conclusion. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.PhaseIX.Classical
open KnotChoice Kleinian PhaseVIII Bordered
variable (mapping : ∀ g hg,Surface.EssentialLaws g hg)
    (surfaces : NormalForms) (boundary : BoundaryTheorem)
    (circles : SurfaceBanks.PageRegion.JordanBicollars) (arcs : ProperArcNeighborhoods)
    (orient : FundamentalClassTheorem) (disks : PalaisArc.Disks) (domain : InvarianceOfDomain)
    (cusp : Horoball.OpenCuspTheorem) (rep : GeometricLattice.Rigidity)
    (free : GeometricLattice.Free)
    (knots : SilverWhitten.ClassicalSupply)

include mapping surfaces boundary circles arcs orient disks domain cusp rep free knots in
theorem theorem_1_1 : Theorem_1_1 :=
  (classical_base mapping surfaces boundary circles arcs orient disks domain cusp rep free
    (SilverWhitten.geometric_of_groups disks domain _ (SilverWhitten.groups_of_classical knots))).1

include mapping surfaces boundary circles arcs orient disks domain cusp rep free knots in
theorem corollary_1_2 : Corollary_1_2 :=
  (classical_base mapping surfaces boundary circles arcs orient disks domain cusp rep free
    (SilverWhitten.geometric_of_groups disks domain _ (SilverWhitten.groups_of_classical knots))).2

end EmbeddedSurfaces.Geometry.PhaseIX.Classical
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Classical.theorem_1_1
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Classical.corollary_1_2
