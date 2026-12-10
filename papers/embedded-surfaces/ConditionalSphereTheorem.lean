import SignedFamilyAssembly
import OrientedFamilyConclusion
import ClassicalKnotInputs
import OrderedChartReflection

/-! The simultaneous oriented geometric target in the standard four-sphere,
with the surface, local homology and classical knot theorems explicit. -/
noncomputable section
open Function Set Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 6500
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.ConditionalSphere
open Seed Seed.FillTransport Labels Rim Rim.History KnotChoice
open ProductChartTurn

attribute [local irreducible] Embedded.perform DiskHistory.preliminary integralOrientation
  ProductMarking.actual DiskWhiskers.base Horizontal.base AnnularCut.removed

/-- Mapping class and local homology theorems on the parameter surface before any knot or surgery is chosen. -/
structure SurfaceLaws (g : ℕ) (hg : 3≤g) where
  transitive : PositiveTransitive (integralOrientation g (lt_of_lt_of_le (by decide : 0<3) hg))
  representatives : SmoothRepresentatives (integralOrientation g (lt_of_lt_of_le (by decide : 0<3) hg))
  twists : TwistAction (closedSurface g (lt_of_lt_of_le (by decide : 0<3) hg))
  connected : DualGraphConnected (closedSurface g (lt_of_lt_of_le (by decide : 0<3) hg))
  generators : List (NonsepVertex (closedSurface g (lt_of_lt_of_le (by decide : 0<3) hg)))
  generate : twists.Generates generators
  centerless : Subgroup.center (MappingClass (closedSurface g (lt_of_lt_of_le (by decide : 0<3) hg)))=⊥
  simpleIsotopy : SimpleIsotopy (closedSurface g (lt_of_lt_of_le (by decide : 0<3) hg))
  simplex : ChartBasis 1 (surface g)
  localization : GlobalLocal 2 (surface g)

/-- The geometric placement input and the ordinary surface laws can be supplied separately. -/
structure SurfaceInputs (g : ℕ) (hg : 3≤g) extends SurfaceLaws g hg where
  classification : CompactArcClassification (closedSurface g (lt_of_lt_of_le (by decide : 0<3) hg))

private theorem round_from_charts (k : ℕ) (h : ChartBasis k (StandardSphere (k+1))) :
    ∃ o : Orientation (k+1) (StandardSphere (k+1)),IsRoundOrientation o :=
  (ChartLocalization.round_of_simplex_basis k (h _ (RoundOrientationChart.chart_embedding _))).exists

private theorem from_family {g : ℕ} (hg : 3≤g) (h : SurfaceInputs g hg)
    {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
    (r₁ : IsRoundOrientation o₁) (r₃ : IsRoundOrientation o₃)
    (o₄ : Orientation 4 (StandardSphere 4)) (fourSimplex : ChartBasis 3 (StandardSphere 4))
    (J : Covered o₁ o₃) (data : FamilyAtFinalCharts hg J) :
    FamilyConclusion g (roundSphere 4 (by decide) o₄) J.knot := by
  obtain ⟨u,q,Y,n,props,dist,_⟩:=data
  let pos : 0<g := lt_of_lt_of_le (by decide : 0<3) hg
  let S:=closedSurface g pos
  let X:=roundSphere 4 (Nat.zero_lt_succ 3) fourSphereOrientation
  have turns (i : ℕ) : ∃ o : Orientation 2 (surface g),ChartTurn ((Y i).reorient o o₄) u :=
    turn_of_local_classes (S:=S) (X:=X) (Y i) u o₄ h.simplex h.localization fourSimplex (sphere_globalLocal 3)
  exact family_conclusion_of_turns (S:=S) (X:=X) (g:=g) o₄ J r₁ r₃ (closedSurface_hasGenus g pos)
    Y u n (fun r=>(props r).2.2.2.1) dist (fun r=>(props r).2.2.2.2.2) turns

/-- Every quantifier and every conclusion of the original sphere target are
retained. All premises concern ordinary surfaces, local homology or knots in
three dimensions. No surface in four dimensions is an input. -/
theorem theorem_1_1 (surfaces : ∀ g hg,SurfaceInputs g hg)
    (circleSimplex : ChartBasis 0 (StandardSphere 1)) (threeSimplex : ChartBasis 2 (StandardSphere 3))
    (fourSimplex : ChartBasis 3 (StandardSphere 4))
    (knots : ∀ o₁ o₃,IsRoundOrientation o₁ → IsRoundOrientation o₃ → ClassicalInputs o₁ o₃) :
    Theorem_1_1 := by
  obtain ⟨o₁,r₁⟩:=round_from_charts 0 circleSimplex
  obtain ⟨o₃,r₃⟩:=round_from_charts 2 threeSimplex
  obtain ⟨o₄,r₄⟩:=round_from_charts 3 fourSimplex
  intro g hg K
  let h:=surfaces g hg
  let k:=knots o₁ o₃ r₁ r₃
  obtain ⟨J,knot_eq⟩:=covered_of_meridian o₁ o₃ k.duality K
  have constructed : FamilyAtFinalCharts hg J := from_classical_knots_at_final_charts hg J h.transitive
    h.representatives h.twists h.connected h.generators h.generate h.centerless h.classification
    h.simpleIsotopy k.hyperbolic k.volume k.seifert k.forms k.presentation k.friedl k.kalfagianni
    k.rigidity k.straight k.groupFacts (fun A B a b v=>k.covers.comparison A B a b v)
  refine ⟨o₄,r₄,?_⟩
  rw [←knot_eq]
  exact from_family hg h r₁ r₃ o₄ fourSimplex J constructed

end EmbeddedSurfaces.Geometry.ConditionalSphere
#print axioms EmbeddedSurfaces.Geometry.ConditionalSphere.theorem_1_1
