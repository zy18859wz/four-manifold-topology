import OrderedLocal.SimplexPair
import Lean.Util.CollectAxioms

/-! Executable signed regressions. These run independently of the proof target and inspect
the transitive axioms of the geometric, chain, and signed class comparisons. -/

noncomputable section
open CategoryTheory Convexity AlgebraicTopology
open EmbeddedSurfaces.Geometry EmbeddedSurfaces.Geometry.LocalOrientation
open EmbeddedSurfaces.Geometry.ChartLocalization TauCeti
set_option backward.isDefEq.respectTransparency false

namespace IndependentOrientation.SignedChecks

/-- All faces of the very simplex used in the relative quotient miss the origin. -/
theorem face_avoids_origin (k : ℕ) (i : Fin (k+2)) (x : Simplex k) :
    ordered (realChart k) ((boundaryFace i x).val) ≠ 0 :=
  (Radial.inclusion (k+1) (boundaryFace i x)).property

/-- The connecting map for the Euclidean segment, viewed in the ordinary group, sends the
original relative segment to the positive endpoint class minus the negative endpoint class. -/
theorem segment_connecting :
    let P := puncture (0 : Fin 1 → ℝ)
    let j := Radial.inclusion 1
    reducedInclusion P.snd 0
      (P.reducedSingularHomologyδ R 0 (orderedClass (realChart 0) Function.injective_id)) =
      singularHomology₀Section R (X := P.snd) (j (intervalVertex 1)) (1 : ℤ) -
      singularHomology₀Section R (X := P.snd) (j (intervalVertex 0)) (1 : ℤ) := by
  dsimp only
  rw [coordinate_boundary_ordinary 0, interval_class, map_sub]
  let f := TopCat.ofHom (Radial.inclusion 1)
  exact congrArg₂ (· - ·)
    (ConcreteCategory.congr_hom (singularHomology₀Section_naturality R f (intervalVertex 1)) (1 : ℤ))
    (ConcreteCategory.congr_hom (singularHomology₀Section_naturality R f (intervalVertex 0)) (1 : ℤ))

/-- The first three scalar regressions check the literal ordered class in every dimension. -/
theorem local_signs (k : ℕ) :
    let γ := orderedClass (realChart k) Function.injective_id
    (localCoordinate k).hom γ = (1 : ℤ) ∧
    (localCoordinate k).hom ((0 : ℤ) • γ) = (0 : ℤ) ∧
    (localCoordinate k).hom (-γ) = (-1 : ℤ) := by
  refine ⟨localCoordinate_class k, localCoordinate_multiple k 0, ?_⟩
  rw [map_neg, localCoordinate_class]

/-- The equator comparison for the triangle in reduced homology before applying its
monomorphism into the ordinary zeroth homology of the intersection. -/
theorem triangle_reduced :
    faceConnecting 0 (boundaryClass 1) =
      (reducedSingularHomologyFunctor R 0).map (TopCat.ofHom (Cover.equator (k:=1)))
        (reducedBoundaryClass 0) :=
  faceConnecting_boundary 0

/- Check all listed declarations against the allowed foundational axioms using Lean's
transitive declaration inspector. A failed row makes this source fail compilation. -/
open Lean Elab Command Meta in
elab "#signed_axioms" names:ident+ : command => liftTermElabM do
  for syntaxName in names do
    let decl ← resolveGlobalConstNoOverload syntaxName
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unexpected transitive axiom {ax} in {decl}"
    logInfo m!"SIGNED_AXIOMS {decl} [{String.intercalate "," (axioms.toList.map toString)}]"

#signed_axioms orderedCycle_val face_avoids_origin d_simplex boundaryFace_vertex map_boundaryChain
  boundaryCycle_val boundaryChain_interval endpoint_coordinates endpointCoordinate_boundary
  endpointCoordinate_neg_boundary segment_connecting triangle_reduced triangle_connecting
  triangle_vertex triangle_equator_augment firstFace_boundary otherFaces_boundary
  faceConnecting_boundary coordinate_boundary_chain coordinate_boundary_reduced
  boundaryCoordinate_class localCoordinate_class localCoordinate_multiple local_signs
  coordinate_center coordinate_edge Radial.retract_inclusion Radial.homotopy_fixes
  Radial.simplexHomotopy_fixes Cover.U_eq_apex_compl Cover.V_eq_pole_compl
  SimplexPair.cycle_val SimplexPair.boundary_fundamental SimplexPair.signedCoordinate_fundamental
  SimplexPair.fundamental_basis
  SimplexPair.map_fundamental SimplexPair.isIso_toEuclidean euclideanBasis

end IndependentOrientation.SignedChecks
