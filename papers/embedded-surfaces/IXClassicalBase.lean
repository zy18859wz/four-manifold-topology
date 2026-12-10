import IXPrincipal
import IXEssentialTwists
import IXHaarRigidity

/-! The geometric family endpoints with the torsion-free discrete faithful
representation theorem stated using hyperbolic covolume and essential twists. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.PhaseIX
open KnotChoice Kleinian PhaseVIII Bordered

theorem classical_base (mapping : ∀ g hg,Surface.EssentialLaws g hg)
    (normal : NormalForms) (boundary : BoundaryTheorem)
    (circles : SurfaceBanks.PageRegion.JordanBicollars) (arcs : ProperArcNeighborhoods)
    (orient : FundamentalClassTheorem) (disks : PalaisArc.Disks) (domain : InvarianceOfDomain)
    (cusp : Horoball.OpenCuspTheorem) (rep : GeometricLattice.Rigidity)
    (free : GeometricLattice.Free)
    (knots : SilverWhitten.GeometricRealization (Mobius.chart Mobius.standard)) :
    Theorem_1_1 ∧ Corollary_1_2 := by
  let M:=Mobius.chart Mobius.standard
  exact simultaneous (fun g hg=>(mapping g hg).laws.apply orient)
    (fun g hg=>Bordered.actual _ (mapping g hg).topological normal boundary arcs orient circles)
    orient disks domain cusp.truncated (GeometricLattice.discrete rep free)
    Mobius.general_isometry_group (GeometricLattice.freeSubgroup free)
    (SilverWhitten.quotient_of_projective M (SilverWhitten.projective_of_compact M (SilverWhitten.compact_of_geometric M knots)))
end EmbeddedSurfaces.Geometry.PhaseIX
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.classical_base
