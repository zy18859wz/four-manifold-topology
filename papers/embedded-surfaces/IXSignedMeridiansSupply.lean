import IXSignedMeridiansFree
import IXSignedReceiver

/-! Assemble the physically signed knot realization from ordinary knot
groups whose infinite cyclic quotients have no prescribed signs. -/
noncomputable section
open Function Set Topology
open scoped MatrixGroups
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
open Kleinian

/-- Either the original receiving parametrization or its smooth reversal
realizes the requested positively marked Laurent module. The open geometric
exterior and the projective lattice are retained in both cases. -/
theorem geometric_of_groups (d : PalaisArc.Disks) (inv : PhaseVIII.InvarianceOfDomain)
    (M : ProjectiveChart) (groups : GroupRealization M) : GeometricRealization M := by
  intro K n
  obtain ⟨L,Γ,tf,pr,reg,all⟩:=all_tubes_up_to_sign M groups K n
  obtain ⟨T⟩:=Compact.exists_tube d inv L
  obtain ⟨S⟩:=Compact.exists_tube d inv K
  obtain ⟨⟨e⟩,h|h⟩:=all T S
  · exact ⟨L,T,S,Γ,tf,pr,⟨e⟩,reg,h⟩
  · obtain ⟨a⟩:=h
    let U:=Receiver.tube T
    have eqn:interior U.product.exterior=interior T.product.exterior:=congrArg interior (Receiver.exterior_eq T)
    exact ⟨Receiver.reversed L,U,S,Γ,tf,pr,⟨e.trans (Homeomorph.setCongr eqn.symm)⟩,reg,
      ⟨(Receiver.invariant T).trans a⟩⟩
end EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.geometric_of_groups
