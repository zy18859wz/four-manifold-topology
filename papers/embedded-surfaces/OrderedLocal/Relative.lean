import VIIISimplexGeometry
import TauCeti.AlgebraicTopology.Singular.ReducedRelative

/-! Boundary evaluation for the actual coefficient-one Euclidean simplex. -/
noncomputable section
open CategoryTheory Convexity AlgebraicTopology
open EmbeddedSurfaces.Geometry EmbeddedSurfaces.Geometry.ChartLocalization
open EmbeddedSurfaces.Geometry.LocalOrientation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace IndependentOrientation

/-- Each edge starting at the zeroth vertex is the corresponding positive coordinate vector. -/
theorem coordinate_edge {n : ℕ} (i : Fin n) :
    coordinate n (StdSimplex.single i.succ) - coordinate n (StdSimplex.single 0) =
      Pi.single i (1 : ℝ) := by
  classical
  ext j
  simp [coordinate, simplexCoordinates, StdSimplex.weights_single, Finsupp.single_apply,
    Pi.single_apply, eq_comm]

/-- Boundary evaluation in an arbitrary dimension. The chain equation is in the ambient
singular chains, before projection to the relative quotient. -/
theorem relative_boundary_of_lift {k : ℕ}
    (z : (chains (puncture (0 : Fin (k+1) → ℝ)).snd).cycles k)
    (hz : let P := puncture (0 : Fin (k+1) → ℝ)
          ((TauCeti.singularChains ℤ).map P.map).f k ((chains P.snd).iCycles k z) =
          (chains (Fin (k+1) → ℝ)).d (k+1) k (simplexChain (ordered (realChart k)))) :
    (puncture (0 : Fin (k+1) → ℝ)).singularHomologyδ R (k+1) k rfl
      (orderedClass (realChart k) Function.injective_id) =
      (chains (puncture (0 : Fin (k+1) → ℝ)).snd).homologyπ k z := by
  let P := puncture (0 : Fin (k+1) → ℝ)
  let L := P.singularChainComplexShortComplex R
  let u := realChart k
  let x : L.X₂.X (k+1) := simplexChain (ordered u)
  let c : L.X₃.cycles (k+1) := orderedCycle u Function.injective_id
  have hx : (L.g.f (k+1)).hom x = (L.X₃.iCycles (k+1)).hom c :=
    (orderedCycle_val u Function.injective_id).symm
  change ((P.shortExact_singularChainComplexShortComplex R).δ (k+1) k rfl).hom
    ((L.X₃.homologyπ (k+1)).hom c) = _
  exact (P.shortExact_singularChainComplexShortComplex R).moduleCat_δ_homologyπ
    (k+1) k rfl c x hx z hz

/-- The same signed calculation with the reduced connecting map, after its canonical
injection into ordinary homology. This form includes degree zero. -/
theorem reduced_relative_boundary_of_lift {k : ℕ}
    (z : (chains (puncture (0 : Fin (k+1) → ℝ)).snd).cycles k)
    (hz : let P := puncture (0 : Fin (k+1) → ℝ)
          ((TauCeti.singularChains ℤ).map P.map).f k ((chains P.snd).iCycles k z) =
          (chains (Fin (k+1) → ℝ)).d (k+1) k (simplexChain (ordered (realChart k)))) :
    let P := puncture (0 : Fin (k+1) → ℝ)
    (TauCeti.reducedSingularHomologyι R k).app P.snd
      (P.reducedSingularHomologyδ R k (orderedClass (realChart k) Function.injective_id)) =
      (chains P.snd).homologyπ k z := by
  dsimp only
  rw [← ModuleCat.comp_apply, TopPair.reducedSingularHomologyδ_comp_ι]
  exact relative_boundary_of_lift z hz

end IndependentOrientation
