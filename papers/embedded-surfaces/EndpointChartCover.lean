import PhysicalHistoryLaurent
import ActualHistoryTotal
import MarkedSurfaceCover

/-! A single oriented chart loop at an endpoint constructs the actual
positive cyclic cover and identifies its Laurent module. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History
open RimIncidence
variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X) (q : S.carrier)

def ChartTurn : Prop := ∃ (x : OpenComplement B.map) (a : Path (B.section q) x) (m : Path x x),
  IsPositiveMeridian B.map S.orientation X.orientation m.toContinuousMap ∧
  IsConj (SurfaceGroupCover.rebase a (toLoop (.mk m))) (Boundary.meridian B.tube.boundary q)

/-- No cyclic cover or compatibility of deck generators is a premise. -/
theorem cover_at_turn (n : B.NormalizedAt q) (h : ChartTurn B q) :
    ∃ P : SignedCover B,Nonempty (P.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] Alexander.Carrier (PhysicalLaurent.mark B q n)) := by
  obtain ⟨x,a,m,pos,turn⟩:=h
  let answer:=SurfaceGroupCover.realizeAt B.surfaceIn (PhysicalLaurent.mark B q n) (MulEquiv.refl _)
    (PhysicalLaurent.generated B q n) a m pos turn
  exact ⟨answer.1,⟨answer.2⟩⟩
end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.cover_at_turn
