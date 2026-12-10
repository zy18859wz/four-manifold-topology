import ClassicalSphereTheorem
import PortableSphereFamily
import AmbientPortableFamily

/-! Insert one family of actual smooth surfaces in a coordinate ball of
each simply connected ambient four-manifold. All group, meridian, module
and mapping-class comparisons refer to those same inserted surfaces. -/
noncomputable section
open Function Set Topology OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
namespace EmbeddedSurfaces.Geometry.ConditionalAmbient
open ConditionalSphere Seed Seed.FillTransport Rim Rim.History KnotChoice ProductChartTurn

private theorem from_portable {g : ℕ} (hg : 3≤g) (h : SurfaceLaws g hg)
    {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
    (J : Covered o₁ o₃) (r₁ : IsRoundOrientation o₁) (r₃ : IsRoundOrientation o₃)
    (X : ClosedOriented 4) [SimplyConnectedSpace X.carrier]
    (chartX : ChartBasis 3 X.carrier) (localX : GlobalLocal 4 X.carrier)
    (family : PortableFamily hg J) : FamilyConclusion g X J.knot := by
  obtain ⟨u,q,Y,n,props,sep⟩:=family
  let pos : 0<g:=lt_of_lt_of_le (by decide : 0<3) hg
  let x : X.carrier:=Classical.arbitrary X.carrier
  exact AmbientTransfer.inserted_family (closedSurface_hasGenus g pos) J r₁ r₃ Y u q n
    (fun i=>(props i).2.1) (fun i=>(props i).2.2.2.1) sep
    (fun i=>(props i).2.2.2.2) X x h.simplex h.localization chartX localX

/-- The complete original arbitrary-ambient conclusion under ordinary
surface, local homology and three-dimensional knot inputs. No inserted
surface, marked exterior or positive cover is a hypothesis. -/
theorem corollary_1_2
    (surfaces : ∀ g hg,SurfaceLaws g hg)
    (boundary : ∀ g (hg : 3≤g),SpanningArc.BoundaryClassification
      (closedSurface g (lt_of_lt_of_le (by decide : 0<3) hg)))
    (spanning : SpanningArc.Transitivity)
    (circleSimplex : ChartBasis 0 (StandardSphere 1))
    (threeSimplex : ChartBasis 2 (StandardSphere 3))
    (ambient : ∀ X : ClosedOriented 4, SimplyConnectedSpace X.carrier →
      ChartBasis 3 X.carrier ∧ GlobalLocal 4 X.carrier)
    (knots : ∀ o₁ o₃,IsRoundOrientation o₁ → IsRoundOrientation o₃ → ClassicalInputs o₁ o₃) :
    Corollary_1_2 := by
  obtain ⟨o₁,r₁⟩:=(ChartLocalization.round_of_simplex_basis 0
    (circleSimplex _ (RoundOrientationChart.chart_embedding _))).exists
  obtain ⟨o₃,r₃⟩:=(ChartLocalization.round_of_simplex_basis 2
    (threeSimplex _ (RoundOrientationChart.chart_embedding _))).exists
  intro X conn g hg K
  let :=conn
  let h:=surfaces g hg
  let k:=knots o₁ o₃ r₁ r₃
  let laws : SurfaceInputs g hg := ⟨h,SpanningArc.relative (boundary g hg) spanning⟩
  obtain ⟨J,eqK,made⟩:=portable_of_bare_knot hg K laws k
  rw [←eqK]
  exact from_portable hg h J r₁ r₃ X (ambient X conn).1 (ambient X conn).2 made

end EmbeddedSurfaces.Geometry.ConditionalAmbient
#print axioms EmbeddedSurfaces.Geometry.ConditionalAmbient.corollary_1_2
