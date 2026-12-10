import EmbeddedSurfaces.Geometry.SeedPhysicalBridge
import EmbeddedSurfaces.Geometry.SeedOddPeripheralMarks

/-! The actual second HNN route at the signed exceptional core, with
the same fixed access used to mark its peripheral subgroup. -/
noncomputable section
open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Seed.OddMarkedRoute
open PageCover PageBoundary ProductMarking OddPeripheralMarks
attribute [local irreducible] ProductMarking.actual
variable (r : ℕ)
local notation "g₀" => 2*r+1
local notation "D" => oddRegions r
local notation "P" => cover (oddRegions r)
private def proj : C((P).E () true,Page g₀) := ⟨fun x => x.val.val.1,by fun_prop⟩

def approach : Path (south g₀) (proj r (exceptionalPoint r)) :=
  (rootPath D true).trans ((exceptionalPath r).map (proj r).continuous)

theorem approach_mark : (approach r).cast rfl (exceptionalPoint_eq r).symm = exceptionalAccess r :=
  (exceptionalAccess_eq r).symm

/-- Move along the upper copy of the exceptional access, descend at its
actual marked fiber, and return along the same access on the lower page. -/
def route : Path (Horizontal.upper g₀ (south g₀)) (Horizontal.lower g₀ (south g₀)) :=
  ((approach r).map (Horizontal.upper g₀).continuous).trans
    ((((edgeDescent D true).evalAt (exceptionalPoint r))).trans ((approach r).map (Horizontal.lower g₀).continuous).symm)

theorem fiber_value (t : unitInterval) :
    (edgeDescent D true).evalAt (exceptionalPoint r) t=OddAccess.down r t := by
  apply Subtype.ext
  exact congrArg (fun z : Page g₀ => ((actual g₀).symm (z,unitInterval.symm t)).val) (exceptionalPoint_eq r)

theorem route_class : ((P).connectingPath () true).map ((surfaceEquiv g₀).symm : C(wall g₀,surface g₀))=.mk (route r) := by
  rw [route,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm]
  exact connector_at D true (exceptionalPath r)

/-- The stable letter is the second marked crossing followed by the inverse
of the southern crossing, already in the original physical surface group. -/
theorem letter : oddBridge r (.refl _) = toLoop
    (Path.Homotopic.Quotient.mk (route r) ▷ (Path.Homotopic.Quotient.mk (Horizontal.lambda g₀)).symm) := by
  rw [odd_rooted_letter,←rootedRoute_class,route_class]

end EmbeddedSurfaces.Geometry.Seed.OddMarkedRoute
#print axioms EmbeddedSurfaces.Geometry.Seed.OddMarkedRoute.fiber_value
#print axioms EmbeddedSurfaces.Geometry.Seed.OddMarkedRoute.letter
