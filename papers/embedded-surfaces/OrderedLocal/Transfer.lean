import OrderedLocal.Radial
import OrderedLocal.Relative
import OrderedLocal.Boundary

/-! The Euclidean pair's reduced connecting map on the ordered class. Its lift is
the original affine simplex, and its boundary is the pushforward of the signed
cycle on the abstract simplex boundary by the actual restricted coordinates. -/
noncomputable section
open CategoryTheory AlgebraicTopology
open EmbeddedSurfaces.Geometry EmbeddedSurfaces.Geometry.ChartLocalization
open EmbeddedSurfaces.Geometry.LocalOrientation
set_option backward.isDefEq.respectTransparency false
namespace IndependentOrientation

/-- The differential of the ambient lift is literally the double inclusion of the
alternating chain. The equality precedes passage to homology. -/
theorem coordinate_boundary_chain (k : ℕ) :
    let P := puncture (0 : Fin (k+1) → ℝ)
    ((TauCeti.singularChains ℤ).map P.map).f k
      ((chainMap (Radial.inclusion (k+1))).f k (boundaryChain k)) =
      (chains (Fin (k+1) → ℝ)).d (k+1) k (simplexChain (ordered (realChart k))) := by
  dsimp only
  rw [boundaryChain, map_sum, map_sum, d_simplex]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, map_zsmul, chainMap_simplex]
  apply congrArg (fun c => ((-1 : ℤ)^i.val) • c)
  exact chainMap_simplex ⟨Subtype.val, continuous_subtype_val⟩ _

/-- The signed reduced boundary, viewed in ordinary homology (including degree zero). -/
theorem coordinate_boundary_ordinary (k : ℕ) :
    let P := puncture (0 : Fin (k+1) → ℝ)
    (TauCeti.reducedSingularHomologyι R k).app P.snd
      (P.reducedSingularHomologyδ R k (orderedClass (realChart k) Function.injective_id)) =
      HomologicalComplex.homologyMap (chainMap (Radial.inclusion (k+1))) k (boundaryClass k) := by
  dsimp only
  refine Eq.trans ?_ (HomologicalComplex.moduleCat_homologyMap_homologyπ
    (chainMap (Radial.inclusion (k+1))) k (boundaryCycle k)).symm
  apply reduced_relative_boundary_of_lift
  dsimp only
  let P := puncture (0 : Fin (k+1) → ℝ)
  let f := chainMap (Radial.inclusion (k+1))
  have h := HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ k f (boundaryCycle k)
  refine Eq.trans (congrArg (((TauCeti.singularChains ℤ).map P.map).f k) ?_)
    (coordinate_boundary_chain k)
  exact h.trans (congrArg (f.f k) (boundaryCycle_val k))

/-- The actual reduced relative boundary sends the ordered Euclidean generator candidate
to the image of the given reduced lift of the alternating class, with positive sign. -/
theorem coordinate_boundary_reduced (k : ℕ)
    (z : (TauCeti.reducedSingularHomologyFunctor R k).obj (TopCat.of (Boundary (k+1))))
    (hz : (TauCeti.reducedSingularHomologyι R k).app _ z = boundaryClass k) :
    let P := puncture (0 : Fin (k+1) → ℝ)
    P.reducedSingularHomologyδ R k (orderedClass (realChart k) Function.injective_id) =
      (TauCeti.reducedSingularHomologyFunctor R k).map (TopCat.ofHom (Radial.inclusion (k+1))) z := by
  dsimp only
  apply (ModuleCat.mono_iff_injective ((TauCeti.reducedSingularHomologyι R k).app _)).mp inferInstance
  rw [coordinate_boundary_ordinary, ← hz]
  let f := TopCat.ofHom (Radial.inclusion (k+1))
  have h := (TauCeti.reducedSingularHomologyι R k).naturality f
  exact (congrArg (fun g => ModuleCat.Hom.hom g z) h).symm

end IndependentOrientation
