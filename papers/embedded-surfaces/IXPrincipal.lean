import IXAssembly
import IXArcPlacement
import IXHyperClassification
import IXHyperDeepHoroball
import IXSilverPositive

/-! Joint geometric assembly through the actual arc placement, the standard
projective action and the compact-exterior Alexander invariant. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.PhaseIX
open KnotChoice Kleinian PhaseVIII Bordered

theorem reduced (mapping : ∀ g hg, Surface.Laws g hg)
    (normal : NormalForms) (boundary : BoundaryTheorem)
    (circles : SurfaceBanks.PageRegion.JordanBicollars) (arcs : ProperArcNeighborhoods)
    (orient : FundamentalClassTheorem) (disks : PalaisArc.Disks) (domain : InvarianceOfDomain)
    (cusp : Horoball.OpenCuspTheorem) (rep : Mobius.ProjectiveRigidity Mobius.standard)
    (free : (Mobius.chart Mobius.standard).subgroupFree)
    (knots : SilverWhitten.GeometricRealization (Mobius.chart Mobius.standard)) :
    Theorem_1_1 ∧ Corollary_1_2 := by
  let M:=Mobius.chart Mobius.standard
  exact simultaneous (fun g hg=>(mapping g hg).apply orient)
    (fun g hg=>Bordered.actual _ (mapping g hg).topological normal boundary arcs orient circles)
    orient disks domain cusp.truncated (Mobius.discrete_rigidity Mobius.standard rep)
    Mobius.general_isometry_group (M.free free)
    (SilverWhitten.quotient_of_projective M (SilverWhitten.projective_of_compact M (SilverWhitten.compact_of_geometric M knots)))
end EmbeddedSurfaces.Geometry.PhaseIX
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.reduced
