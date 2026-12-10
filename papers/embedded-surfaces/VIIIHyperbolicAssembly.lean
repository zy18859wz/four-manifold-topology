import VIIIPortableFamily

/-! The full geometric implications from the infinite-index Betti estimate,
finite-cover volume multiplicativity, and the remaining classical inputs. -/
noncomputable section
open Function Set Topology OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
namespace EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex
open ConditionalSphere Seed Seed.FillTransport Rim Rim.History ProductChartTurn

private theorem arbitrary_ambient {g : ℕ} (hg : 3≤g) (h : SurfaceLaws g hg)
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


/-- Reorient one infinite subsequence after seeing the physical chart turns.
All signed separation tests concern the same normalized surfaces. -/
private theorem sphere {g : ℕ} (hg : 3≤g) (h : SurfaceLaws g hg)
    {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
    (J : Covered o₁ o₃) (r₁ : IsRoundOrientation o₁) (r₃ : IsRoundOrientation o₃)
    (o₄ : Orientation 4 (StandardSphere 4)) (chart : ChartBasis 3 (StandardSphere 4))
    (family : PortableFamily hg J) : FamilyConclusion g (roundSphere 4 (by decide) o₄) J.knot := by
  obtain ⟨u,q,Y,n,props,sep⟩:=family
  let pos : 0<g:=lt_of_lt_of_le (by decide : 0<3) hg
  let S:=closedSurface g pos
  let X:=roundSphere 4 (Nat.zero_lt_succ 3) fourSphereOrientation
  apply family_conclusion_of_turns (S:=S) (X:=X) o₄ J r₁ r₃ (closedSurface_hasGenus g pos) Y u n
  · intro i
    exact AmbientTransfer.top_eq_bot (Y i) (q i) (props i).2.1 (props i).2.2.2.1 (sphere_globalLocal 3)
  · intro i j ne
    exact AmbientTransfer.inequivalent (Y i) (Y i) (q i) (MulEquiv.refl _) (MulEquiv.refl _)
      rfl rfl (props i).2.1 (props j).2.1 (sep i j ne)
  · exact fun i=>(props i).2.2.2.2
  · exact fun i=>turn_of_local_classes (S:=S) (X:=X) (Y i) u o₄ h.simplex h.localization chart (sphere_globalLocal 3)

theorem theorem_1_1
    (surfaces : ∀ g hg,SurfaceLaws g hg)
    (boundary : ∀ g (hg : 3≤g),SpanningArc.BoundaryClassification
      (closedSurface g (lt_of_lt_of_le (by decide : 0<3) hg)))
    (spanning : SpanningArc.Transitivity)
    (circleSimplex : ChartBasis 0 (StandardSphere 1))
    (threeSimplex : ChartBasis 2 (StandardSphere 3))
    (fourSimplex : ChartBasis 3 (StandardSphere 4))
    (knots : ∀ o₁ o₃,IsRoundOrientation o₁ → IsRoundOrientation o₃ → Inputs o₁ o₃) :
    Theorem_1_1 := by
  obtain ⟨o₁,r₁⟩:=(ChartLocalization.round_of_simplex_basis 0
    (circleSimplex _ (RoundOrientationChart.chart_embedding _))).exists
  obtain ⟨o₃,r₃⟩:=(ChartLocalization.round_of_simplex_basis 2
    (threeSimplex _ (RoundOrientationChart.chart_embedding _))).exists
  obtain ⟨o₄,r₄⟩:=(ChartLocalization.round_of_simplex_basis 3
    (fourSimplex _ (RoundOrientationChart.chart_embedding _))).exists
  intro g hg K
  let h:=surfaces g hg
  let k:=knots o₁ o₃ r₁ r₃
  let laws : SurfaceInputs g hg := ⟨h,SpanningArc.relative (boundary g hg) spanning⟩
  obtain ⟨J,eqK⟩:=covered_of_meridian o₁ o₃ k.duality K
  refine ⟨o₄,r₄,?_⟩
  rw [←eqK]
  exact sphere hg h J r₁ r₃ o₄ fourSimplex (portable hg laws k J)

theorem corollary_1_2
    (surfaces : ∀ g hg,SurfaceLaws g hg)
    (boundary : ∀ g (hg : 3≤g),SpanningArc.BoundaryClassification
      (closedSurface g (lt_of_lt_of_le (by decide : 0<3) hg)))
    (spanning : SpanningArc.Transitivity)
    (circleSimplex : ChartBasis 0 (StandardSphere 1))
    (threeSimplex : ChartBasis 2 (StandardSphere 3))
    (ambient : ∀ X : ClosedOriented 4, SimplyConnectedSpace X.carrier →
      ChartBasis 3 X.carrier ∧ GlobalLocal 4 X.carrier)
    (knots : ∀ o₁ o₃,IsRoundOrientation o₁ → IsRoundOrientation o₃ → Inputs o₁ o₃) :
    Corollary_1_2 := by
  obtain ⟨o₁,r₁⟩:=(ChartLocalization.round_of_simplex_basis 0
    (circleSimplex _ (RoundOrientationChart.chart_embedding _))).exists
  obtain ⟨o₃,r₃⟩:=(ChartLocalization.round_of_simplex_basis 2
    (threeSimplex _ (RoundOrientationChart.chart_embedding _))).exists
  intro X conn g hg K
  let := conn
  let h:=surfaces g hg
  let k:=knots o₁ o₃ r₁ r₃
  let laws : SurfaceInputs g hg := ⟨h,SpanningArc.relative (boundary g hg) spanning⟩
  obtain ⟨J,eqK⟩:=covered_of_meridian o₁ o₃ k.duality K
  have made:=portable hg laws k J
  rw [←eqK]
  exact arbitrary_ambient hg h J r₁ r₃ X (ambient X conn).1 (ambient X conn).2 made

#print axioms sphere
#print axioms arbitrary_ambient
end EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex.theorem_1_1
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex.corollary_1_2
