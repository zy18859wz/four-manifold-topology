import VIIIExcision

/-! Every ordered chart class comes from one ordered Euclidean simplex,
via the actual local singular homology map of the chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory Topology Function
namespace EmbeddedSurfaces.Geometry.LocalOrientation
open ChartLocalization Rim.History.ProductChartTurn
variable {k : ℕ} {Y : Type} [TopologicalSpace Y]

abbrev realChart (k : ℕ) := ContinuousMap.id (Fin (k+1) → ℝ)
def EuclideanSimplexBasis (k : ℕ) : Prop :=
  Bijective (LinearMap.toSpanSingleton ℤ _ (orderedClass (realChart k) injective_id))

theorem ordered_naturality (v : C(Fin (k+1)→ℝ,Y)) (hv : Injective v) :
    TopPair.singularHomologyMap (punctureMap v hv 0) R (k+1)
      (orderedClass (realChart k) injective_id) = orderedClass v hv := by
  let f := punctureMap v hv 0
  let c := TopPair.singularChainComplexMap f R
  let P := puncture ((0:Fin (k+1)→ℝ))
  let Q := puncture (v 0)
  change HomologicalComplex.homologyMap c (k+1)
    ((P.singularChainComplex R).homologyπ _ (orderedCycle (realChart k) _)) = _
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]
  apply congrArg ((Q.singularChainComplex R).homologyπ _)
  apply (Q.singularChainComplex R).moduleCat_iCycles_injective
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
  refine (congrArg (c.f (k+1)) (orderedCycle_val (realChart k) injective_id)).trans ?_
  refine Eq.trans ?_ (orderedCycle_val v hv).symm
  let s := simplexChain (ordered (realChart k))
  have eqn := congrArg (fun a =>
    (a : (TopPair.toSSetPair.obj P).right.chainComplex R ⟶ Q.singularChainComplex R).f (k+1) s)
    (TopPair.singularChainComplexπ_pair_naturality f R)
  change c.f _ ((P.singularChainComplexπ R).f _ s) = (Q.singularChainComplexπ R).f _ _
  refine eqn.symm.trans ?_
  change (Q.singularChainComplexπ R).f _ (((TauCeti.singularChains ℤ).map
    (TopCat.ofHom v)).f _ (TauCeti.simplexChain _ _)) = _
  rw [TauCeti.singularChains_map_f_simplexChain]
  rfl

/-- Excision reduces all chart bases in a given dimension to one explicit
Euclidean relative homology calculation, independently of the ambient manifold. -/
theorem chartBasis_of_euclidean [T1Space Y] (e : EuclideanSimplexBasis k) : ChartBasis k Y := by
  intro v hv
  let f := TopPair.singularHomologyMap (punctureMap v hv.injective 0) R (k+1)
  have : IsIso f := punctureMap_iso v hv 0 (k+1)
  let j := (asIso f).toLinearEquiv
  have factor : (LinearMap.toSpanSingleton ℤ _ (orderedClass v hv.injective)) =
      j.toLinearMap.comp (LinearMap.toSpanSingleton ℤ _ (orderedClass (realChart k) injective_id)) := by
    ext
    simp only [LinearMap.toSpanSingleton_apply_one,LinearMap.comp_apply]
    exact (ordered_naturality v hv.injective).symm
  rw [factor]
  exact j.bijective.comp e

theorem euclidean_iff : EuclideanSimplexBasis k ↔ ChartBasis k (Fin (k+1)→ℝ) :=
  ⟨chartBasis_of_euclidean,fun h=>h (realChart k) IsOpenEmbedding.id⟩

theorem unique_round (e : EuclideanSimplexBasis k) :
    ∃! o : Orientation (k+1) (StandardSphere (k+1)), IsRoundOrientation o :=
  round_of_simplex_basis k ((chartBasis_of_euclidean e) _ (RoundOrientationChart.chart_embedding _))

end EmbeddedSurfaces.Geometry.LocalOrientation
#print axioms EmbeddedSurfaces.Geometry.LocalOrientation.ordered_naturality
#print axioms EmbeddedSurfaces.Geometry.LocalOrientation.chartBasis_of_euclidean
#print axioms EmbeddedSurfaces.Geometry.LocalOrientation.unique_round
#print axioms EmbeddedSurfaces.Geometry.LocalOrientation.euclidean_iff
