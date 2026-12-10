import PolygonSurgeryHistory
import ReflectionTransfer

/-! Moving from the basepoint of the physical parity test to a common
point outside all the surgery bands preserves the initial tests. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History
open Labels RimIncidence RoofStep
variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X)
    {u q : S.carrier} (p : Path q u) (d : BasedCurve S u)

def atStart : BasedCurve S q := ⟨d.toParamCurve,.mk p ▷ d.connector⟩

theorem atStart_element : (atStart p d).element=rebase p d.element := by
  apply toPathClass_injective
  simp [atStart,BasedCurve.element,rebase,DisjointMeridian.atStart,Path.Homotopic.Quotient.trans_assoc]

theorem Embedded.move_first (n : B.NormalizedAt u) (faith : Injective (B.push u))
    (tf : IsMulTorsionFree (Exterior B u))
    (clean : PowerTransport.Clean (Boundary.meridian B.tube.boundary u) (B.push u d.element))
    (reflects : CurveRecovery.reflectsCyclicConjugates (B.push u) d.element) :
    B.NormalizedAt q ∧ Injective (B.push q) ∧ IsMulTorsionFree (Exterior B q) ∧
    PowerTransport.Clean (Boundary.meridian B.tube.boundary q) (B.push q (atStart p d).element) ∧
    CurveRecovery.reflectsCyclicConjugates (B.push q) (atStart p d).element := by
  let a:=(rebase p).symm
  let e:=(rebase (p.map B.section.continuous)).symm
  have square (z) : e (B.push q z)=B.push u (a z) := by
    apply e.symm.injective
    rw [MulEquiv.symm_apply_apply]
    exact ((rebase_naturality B.section p (a z)).symm.trans
      (congrArg (B.push q) ((rebase p).apply_symm_apply z))).symm
  have source : a (atStart p d).element=d.element := by rw [atStart_element]; exact (rebase p).symm_apply_apply _
  have mer : e (Boundary.meridian B.tube.boundary q)=Boundary.meridian B.tube.boundary u :=
    (e.apply_eq_iff_eq_symm_apply).mpr (VerticalMeridian.fiber_transport B.tube.boundary p).symm
  haveI : IsMulTorsionFree (Exterior B u):=tf
  refine ⟨B.normalized_rebase p.symm n,fun x y h=>a.injective (faith ((square x).symm.trans ((congrArg e h).trans (square y)))),
      Function.Injective.isMulTorsionFree e.toMonoidHom e.injective,PowerTransport.pull e ?_,?_⟩
  · rwa [mer,square,source]
  · exact ReflectionTransfer.pull (B.push q) (B.push u) a e square _ (source.symm ▸ reflects)

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.move_first
