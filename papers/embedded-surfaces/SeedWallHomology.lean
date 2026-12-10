import SeedOddHomology
import SphereOrientation
import EmbeddedSurfaces.Geometry.SeedBoundaryCircles
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! Integral homology of the constituent spaces in the two-page cover
of the actual boundary of the marked solid. -/
noncomputable section
open CategoryTheory Limits Set Topology Function TauCeti.HurewiczOne
open OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.WallHomology
open PageCover PageBoundary ProductMarking

abbrev H (n : ℕ) (X : Type) [TopologicalSpace X] := (integralHomology n).obj (TopCat.of X)
abbrev Zmod := ModuleCat.of ℤ ℤ

def homotopyIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) : H n X ≅ H n Y where
  hom := (integralHomology n).map (TopCat.ofHom e.toFun)
  inv := (integralHomology n).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [←Functor.map_comp, ← (integralHomology n).map_id (TopCat.of X)]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor e.left_inv.some _ _
  inv_hom_id := by
    rw [←Functor.map_comp, ← (integralHomology n).map_id (TopCat.of Y)]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor e.right_inv.some _ _

def connectedZero (X : Type) [TopologicalSpace X] [PathConnectedSpace X] : Homology 0 X ≃ₗ[ℤ] ℤ :=
  (asIso ((TopCat.of X).singularHomology₀ε Zmod)).toLinearEquiv

def pageOne (g : ℕ) : Homology 1 (Page g) ≃ₗ[ℤ] (Fin g → ℤ) := by
  letI : PathConnectedSpace (Page g) := by
    letI : PathConnectedSpace HeightBall.Square := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0:Plane) 1).isPathConnected (Metric.nonempty_closedBall.mpr zero_le_one))
    infer_instance
  let e := (MulEquiv.inv' (FundamentalGroup (Page g) (south g))).trans (pageFree g)
  exact ((hurewiczHomologyAddEquiv (X:=TopCat.of (Page g)) (south g)).symm.trans
    (e.abelianizationCongr.toAdditive.trans (linearCoords (Fin g)).toAddEquiv)).toIntLinearEquiv

def bandOne (g : ℕ) (b : Bool) : Homology 1 (band g b) ≃ₗ[ℤ] (Fin g → ℤ) :=
  (homotopyIso (pages g b) 1).symm.toLinearEquiv.trans (pageOne g)

def bandZero (g : ℕ) (hg : 0<g) (b : Bool) : Homology 0 (band g b) ≃ₗ[ℤ] ℤ := by
  let P := cover (regions g hg)
  cases b with
  | true =>
    letI : PathConnectedSpace (band g true) := P.connU
    exact connectedZero _
  | false =>
    letI : PathConnectedSpace (band g false) := P.connV ()
    exact connectedZero _

def wallZero (g : ℕ) : Homology 0 (wall g) ≃ₗ[ℤ] ℤ :=
  ((integralHomology 0).mapIso (TopCat.isoOfHomeo (surfaceEquiv g).symm)).toLinearEquiv.trans
    (connectedZero (surface g))

def wallOne (g : ℕ) (hg : 0<g) : Homology 1 (wall g) ≃ₗ[ℤ] (Fin (2*g) → ℤ) :=
  ((integralHomology 1).mapIso (TopCat.isoOfHomeo (surfaceEquiv g).symm)).toLinearEquiv.trans
    (Cycles.firstHomology g hg)

/-- The entire intersection retracts onto *all* its boundary components. -/
def overlap (g : ℕ) (hg : 0<g) : ContinuousMap.HomotopyEquiv
    ↥(band g true ∩ band g false) (CircuitIndex.Color g × BoundaryCircles.Clock) := by
  letI : ContractibleSpace Middle := (convex_Ioo (1/3:ℝ) (2/3)).contractibleSpace
    (nonempty_Ioo.mpr (by norm_num))
  have es : band g true ∩ band g false = PageCover.seam g univ := by
    ext p
    change (1/3 < p.val.2.val ∧ p.val.2.val < 2/3) ↔ (True ∧ 1/3 < p.val.2.val ∧ p.val.2.val < 2/3)
    exact (true_and _).symm.to_iff
  let A := (Homeomorph.setCongr es).trans (seamEquiv g univ)
  let B := (Homeomorph.setCongr (inter_univ (perimeter g))).trans (BoundaryCircles.equivalence g hg)
  let C := B.toHomotopyEquiv.prodCongr (ContractibleSpace.hequiv_unit Middle).some
  exact (A.toHomotopyEquiv.trans C).trans (Homeomorph.prodUnique _ Unit).toHomotopyEquiv

end EmbeddedSurfaces.Geometry.Seed.WallHomology
