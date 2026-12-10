import AmbientShell
import AmbientShellGroup

/-! The ambient four-manifold side of the based complement identification
for actual sphere surfaces smoothly inserted in a ball. -/
noncomputable section
open Set Function Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000
namespace EmbeddedSurfaces.Geometry.Rim.History.AmbientShell
open RimIncidence AmbientBallInsertion AmbientBallGroup
variable {S : ClosedOriented 2} {o : Orientation 4 (StandardSphere 4)}
variable (B : Embedded S (Sphere o)) (q : S.carrier) (X : ClosedOriented 4) (x : X.carrier)
variable [SimplyConnectedSpace X.carrier]

abbrev inBall := {z : OpenComplement (insert B q X x).parametrization // z.val∈ball X x}

/-- Inclusion of the complement inside the actual insertion ball into the
whole simply connected ambient manifold induces a based group isomorphism. -/
theorem ambient_inclusion (z : inBall B q X x) :
    Bijective (onLoops (into ((Subtype.val : OpenComplement (insert B q X x).parametrization → X.carrier) ⁻¹' ball X x)) z) := by
  let U := ball X x
  obtain ⟨r,hr,packed⟩ := inside B q X x
  let V:=outer B q X x r
  let F:=range (insert B q X x).parametrization
  have off : Disjoint V F := Set.disjoint_left.mpr (by rintro _ h ⟨s,rfl⟩; exact packed s h)
  haveI := ChartedSpace.locallyPathConnectedSpace (Euclid 4) X.carrier
  haveI : ContractibleSpace U := (coordinates B q X x).symm.contractibleSpace
  haveI : SimplyConnectedSpace ↥(U∩V) := shell_simplyConnected B q X x r hr.le
  haveI := AmbientBallGroup.connected B q
  haveI : PathConnectedSpace ↥((Subtype.val : ↥Fᶜ → X.carrier) ⁻¹' U) := (ballComparison B q X x).pathConnectedSpace
  exact AmbientShellGroup.twice U V F (ball_open B q X x) (outer_open B q X x r) (cover B q X x r) off z

/-- Full old and inserted exterior groups, with no condition beyond simple
connectivity of the ambient manifold. -/
def comparison (z : ({B.section q}ᶜ : Set (OpenComplement B.map))) :
    Loops (OpenComplement B.map) z.val ≃*
      Loops (OpenComplement (insert B q X x).parametrization) (ballComparison B q X x z).val :=
  (ballGroup B q X x z).trans (MulEquiv.ofBijective _ (ambient_inclusion B q X x _))

/-- On every common finite loop the isomorphism is given by the specified
chart map followed by the actual ambient inclusion. -/
theorem comparison_on (z : ({B.section q}ᶜ : Set (OpenComplement B.map))) (g : Loops _ z) :
    comparison B q X x z (onLoops (into ({B.section q}ᶜ : Set (OpenComplement B.map))) z g) =
      onLoops (into ((Subtype.val : OpenComplement (insert B q X x).parametrization → X.carrier) ⁻¹' ball X x))
        (ballComparison B q X x z) (onLoops (ballComparison B q X x).toHomotopyEquiv.toFun z g) := by
  change onLoops _ _ (ballGroup B q X x z _) = _
  rw [ballGroup_on]; rfl

end EmbeddedSurfaces.Geometry.Rim.History.AmbientShell
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientShell.ambient_inclusion
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientShell.comparison
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientShell.comparison_on
