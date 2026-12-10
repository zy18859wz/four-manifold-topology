import IXPrincipal
import IXEssentialTwists

/-! The two unchanged geometric targets under explicit surface, manifold and
classical knot theorems. The same indexed family supplies every conclusion. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.PhaseIX.Final
open KnotChoice Kleinian PhaseVIII Bordered
variable (mapping : ∀ g hg,Surface.EssentialLaws g hg)
    (surfaces : NormalForms) (boundary : BoundaryTheorem)
    (circles : SurfaceBanks.PageRegion.JordanBicollars) (arcs : ProperArcNeighborhoods)
    (orient : FundamentalClassTheorem) (disks : PalaisArc.Disks) (domain : InvarianceOfDomain)
    (cusp : Horoball.OpenCuspTheorem) (rep : Mobius.ProjectiveRigidity Mobius.standard)
    (free : (Mobius.chart Mobius.standard).subgroupFree)
    (knots : SilverWhitten.GeometricRealization (Mobius.chart Mobius.standard))

include mapping surfaces boundary circles arcs orient disks domain cusp rep free knots in
theorem theorem_1_1 : Theorem_1_1 :=
  (reduced (fun g hg=>(mapping g hg).laws) surfaces boundary circles arcs orient disks domain cusp rep free knots).1

include mapping surfaces boundary circles arcs orient disks domain cusp rep free knots in
theorem corollary_1_2 : Corollary_1_2 :=
  (reduced (fun g hg=>(mapping g hg).laws) surfaces boundary circles arcs orient disks domain cusp rep free knots).2

end EmbeddedSurfaces.Geometry.PhaseIX.Final
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Final.theorem_1_1
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Final.corollary_1_2
