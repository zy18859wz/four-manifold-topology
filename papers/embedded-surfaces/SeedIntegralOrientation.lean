import SeedWallHomology
import WallMayerVietoris
import PageSecondHomology
import CircleCopies

/-! A global integral orientation and the original genus predicate on the
specific polynomial surface, without any assumed surface orientation. -/
noncomputable section
open Set CategoryTheory OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed
open PageBoundary PageCover ProductMarking WallHomology

def integralOrientation (g : ℕ) (hg : 0<g) : Orientation 2 (surface g) := by
  let P := cover (regions g hg)
  let U := band g true
  let V := band g false
  have uo : IsOpen U := P.openU
  have vo : IsOpen V := P.openV ()
  have uv : U ∪ V = univ := eq_univ_iff_forall.mpr (fun x => (P.cover x).imp_right fun ⟨(),h⟩ => h)
  have van (b : Bool) : Limits.IsZero (H 2 (band g b)) :=
    (PageSecondHomology.page_isZero g).of_iso (homotopyIso (pages g b) 2).symm
  let X := CircuitIndex.Color g × BoundaryCircles.Clock
  let c₁ : Homology 1 X ≃ₗ[ℤ] (CircuitIndex.Color g → ℤ) := by
    unfold X CircuitIndex.Color
    rw [Nat.add_comm 1 (g%2)]
    exact CircleCopies.oneCopies _
  let c₀ : Homology 0 X ≃ₗ[ℤ] (CircuitIndex.Color g → ℤ) := by
    unfold X CircuitIndex.Color
    rw [Nat.add_comm 1 (g%2)]
    exact CircleCopies.zeroCopies _
  let I₁ := (homotopyIso (overlap g hg) 1).toLinearEquiv.trans c₁
  let I₀ := (homotopyIso (overlap g hg) 0).toLinearEquiv.trans c₀
  let e := WallMayerVietoris.topEquiv (X := wall g) (U:=U) (V:=V) uo vo uv
    (van true) (van false) (1+g%2) g I₁ I₀ (bandOne g true) (bandOne g false)
    (wallOne g hg) (bandZero g hg true) (bandZero g hg false) (wallZero g)
  exact e.trans ((integralHomology 2).mapIso (TopCat.isoOfHomeo (surfaceEquiv g).symm)).toLinearEquiv

/-- A concrete closed connected oriented smooth surface of the prescribed
genus. The chosen global generator has no specified local chart sign. -/
def closedSurface (g : ℕ) (hg : 0<g) := orientedSurface g (integralOrientation g hg)

theorem closedSurface_hasGenus (g : ℕ) (hg : 0<g) : HasGenus (closedSurface g hg) g :=
  Cycles.hasGenus g hg _

end EmbeddedSurfaces.Geometry.Seed
#print axioms EmbeddedSurfaces.Geometry.Seed.integralOrientation
#print axioms EmbeddedSurfaces.Geometry.Seed.closedSurface_hasGenus
