import ClassicalFamilyAtCharts

/-! From the external knot choices and compact-surface classification to
one actual family, with only local chart tests in its cover comparison. -/
noncomputable section
open Function Topology OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace EmbeddedSurfaces.Geometry.Seed.FillTransport
open Rim Rim.History Labels RecognizedTower KnotChoice
variable {g : ℕ} (hg : 3≤g)
local notation "pos" => (show 0<g by omega)
local notation "ori" => integralOrientation g pos
local notation "Σ₀" => closedSurface g pos
local notation "Λ" => LaurentPolynomial ℤ
variable {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}

/-- The same countable family carries its surface genus, both actual subgroup
equalities, pairwise inequivalence, and a positive-cover constructor from
the listed local calibration tests. The knot assumptions refer only to
classical knot exteriors and their presentations. -/
theorem from_classical_knots (K : Covered o₁ o₃)
    (trans : PositiveTransitive ori) (smooth : SmoothRepresentatives ori)
    (tw : TwistAction Σ₀) (connected : DualGraphConnected Σ₀) (G : List (NonsepVertex Σ₀))
    (gen : tw.Generates G) (centerless : Subgroup.center (MappingClass Σ₀)=⊥)
    (classify : CompactArcClassification Σ₀) (simple : SimpleIsotopy Σ₀)
    (hyperbolic : ClassicalKnot→Prop) (vol : ClassicalKnot→ℝ)
    (isSeifert : Covered o₁ o₃→Seifert.Form→Prop)
    (existence : ∀ J,∃ V,isSeifert J V)
    (present : ∀ J V,isSeifert J V → Nonempty (J.cover.AlexanderModule ≃ₗ[Λ] Presented V.pairing))
    (friedl : ∀ J V,isSeifert J V → ¬Subsingleton J.cover.AlexanderModule →
      ∃ A W,hyperbolic A.knot ∧ isSeifert A W ∧ Seifert.SEquivalent W V)
    (kalfagianni : ∀ h:ℝ,∃ J V,hyperbolic J.knot ∧ h<vol J.knot ∧ isSeifert J V ∧ IsUnit (matrix V.pairing).det)
    (rigid : ∀ A B : Covered o₁ o₃,hyperbolic A.knot → hyperbolic B.knot →
      Nonempty (A.group ≃* B.group) → vol A.knot=vol B.knot)
    (straight : ∀ A : Covered o₁ o₃,hyperbolic A.knot →
      ∃ m : OrientedLongModel A, OrientedCap.IncompressiblePeriphery m.representative)
    (facts : ∀ A : Covered o₁ o₃,hyperbolic A.knot → HyperbolicGroupFacts A.group)
    (coverDegree : ∀ A B : Covered o₁ o₃,hyperbolic A.knot → hyperbolic B.knot →
      vol A.knot<vol B.knot → Nonempty (ForeignVolumeSeed.Comparison A.group B.group)) :
    ∃ (sharp vert : FramedInput o₁ o₃) (later : ℕ→FramedInput o₁ o₃),
      FamilyAtCharts hg K sharp vert later := by
  obtain ⟨sharp,vert,later,e,zero,vanish,distinct,foreign⟩:=
    framed_supply hyperbolic vol isSeifert existence present friedl kalfagianni rigid straight facts coverDegree K
  exact ⟨sharp,vert,later,classical_family_at_charts hg K sharp vert later e zero vanish distinct foreign
    trans smooth tw connected G gen centerless classify simple⟩
end EmbeddedSurfaces.Geometry.Seed.FillTransport
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.from_classical_knots
