import SurfaceConcordance.FamilyParityChain
import SurfaceConcordance.SpatialCount
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Two consequences of the transverse preimage theorem for a diagonal. The
two maps below are independent. The locality on an open set allows noncompact
configuration spaces. No double-locus invariant or approximation is postulated. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology
open scoped Manifold ContDiff
variable {E F H K P Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace Y]
  [ChartedSpace H P] [ChartedSpace K Y]
variable (J : ModelWithCorners ℝ E H) (J' : ModelWithCorners ℝ F K)

/-- At a coincidence the two tangent target fibers are the same. The difference
of the differentials is the normal derivative to the diagonal. -/
def NormalSurjective (a b : P → Y) (z : P) : Prop :=
  Function.Surjective (fun v : TangentSpace J z =>
    (show F from mfderiv J J' a z v) - (show F from mfderiv J J' b z v))

def Coincidence (a b : P → Y) (U : Set P) := {z : P // a z = b z ∧ z ∈ U}
instance (a b : P → Y) (U : Set P) : TopologicalSpace (Coincidence a b U) :=
  inferInstanceAs (TopologicalSpace {z : P // a z = b z ∧ z ∈ U})

/-- The transverse inverse-image theorem, interior and codimension-one-difference
case. See Guillemin–Pollack, Differential Topology, Ch. 1 §5. -/
axiom External.transverse_curve [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J ∞ P] [IsManifold J' ∞ Y]
    (a b : P → Y) (U : Set P) (hU : IsOpen U)
    (ha : ContMDiff J J' ∞ a) (hb : ContMDiff J J' ∞ b)
    (dim : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (regular : ∀ z ∈ U, a z = b z → J.IsInteriorPoint z ∧ J'.IsInteriorPoint (a z) ∧
      NormalSurjective J J' a b z) :
    Nonempty (ChartedSpace ℝ (Coincidence a b U))

/-- The transverse inverse-image theorem with boundary, for a family of
relative dimension one. At the faces transversality of the slice already
implies transversality of the full map. See Guillemin–Pollack, Ch. 2 §1. -/
axiom External.transverse_surface [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J ∞ P] [IsManifold J' ∞ Y]
    (a b : I × P → Y) (U : Set (I × P)) (hU : IsOpen U)
    (ha : ContMDiff ((𝓡∂ 1).prod J) J' ∞ a) (hb : ContMDiff ((𝓡∂ 1).prod J) J' ∞ b)
    (dim : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (interiors : ∀ z ∈ U, a z = b z → J.IsInteriorPoint z.2 ∧ J'.IsInteriorPoint (a z))
    (bulk : ∀ z ∈ U, a z = b z → 0 < z.1 → z.1 < 1 →
      NormalSurjective ((𝓡∂ 1).prod J) J' a b z)
    (face : ∀ z ∈ U, a z = b z → z.1 = 0 ∨ z.1 = 1 →
      NormalSurjective J J' (fun y => a (z.1,y)) (fun y => b (z.1,y)) z.2) :
    FamilyParity.SurfaceBoundary (Coincidence a b U) {z | z.val.1 = 0 ∨ z.val.1 = 1}

/-- Classification of compact connected topological 1-manifolds without boundary.
David Gale, The Classification of 1-Manifolds, 1987, classification theorem. -/
axiom External.compact_curve_circle (Z : Type*) [TopologicalSpace Z] [T2Space Z]
    [CompactSpace Z] [ConnectedSpace Z] [ChartedSpace ℝ Z] : Nonempty (Z ≃ₜ AddCircle (1:ℝ))

theorem covered_hausdorff {T B : Type*} [TopologicalSpace T] [TopologicalSpace B] [T2Space B]
    {p : T → B} (hc : IsCoveringMap p) : T2Space T := by
  constructor
  intro x y h
  by_cases e : p x = p y
  · exact hc.isSeparatedMap x y e h
  · obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := t2_separation e
    exact ⟨p ⁻¹' u,p ⁻¹' v,hu.preimage hc.continuous,hv.preimage hc.continuous,hx,hy,
      hd.preimage p⟩

end SurfaceConcordance
