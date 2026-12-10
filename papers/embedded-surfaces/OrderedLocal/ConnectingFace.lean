import OrderedLocal.BoundarySplit
import OrderedLocal.MayerVietoris
import OrderedLocal.ReducedBoundary

/-! Evaluation of the open-cover connecting map on the alternating face class. -/
noncomputable section
open CategoryTheory HomologicalComplex
open EmbeddedSurfaces.Geometry EmbeddedSurfaces.Geometry.ChartLocalization TauCeti
set_option backward.isDefEq.respectTransparency false
namespace IndependentOrientation

/-- The signed comparison for any ordered cover carrying the indicated faces. The equator
map agrees pointwise with the zeroth face in its given order. -/
theorem connecting_face {k : ℕ} {U V : Set (Boundary (k+2))}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hfirst : ∀ x, boundaryFace (0 : Fin (k+3)) x ∈ U)
    (hothers : ∀ (i : Fin (k+2)) x, boundaryFace i.succ x ∈ V)
    (e : C(Boundary (k+1), ↥(U ∩ V)))
    (he : ∀ x, (e x).val = boundaryFace (0 : Fin (k+3)) x.val) :
    TopCat.reducedMayerVietorisδ (X := boundarySpace (k+1)) R hU hV hUV k
      (boundaryClass (k+1)) =
      (reducedSingularHomologyFunctor R k).map (TopCat.ofHom e) (reducedBoundaryClass k) := by
  let f := chainMap e
  let c := cyclesMap f k (boundaryCycle k)
  have hc : (chains _).iCycles k c = f.f k (boundaryChain k) := by
    exact (moduleCat_iCycles_cyclesMap_apply _ k f (boundaryCycle k)).trans
      (congrArg (f.f k) (boundaryCycle_val k))
  apply (ModuleCat.mono_iff_injective ((reducedSingularHomologyι R k).app (TopCat.of ↥(U ∩ V)))).mp
    inferInstance
  have hs := MV.split_boundary (X := boundarySpace (k+1)) hU hV hUV k (boundaryCycle (k+1)) c
    (simplexChain (firstFace hfirst)) (otherFaces hothers)
    (by rw [boundaryCycle_val]; exact boundary_decomposition hfirst hothers)
    (by rw [hc]; exact (firstFace_boundary e he hfirst).symm)
    (by rw [hc]; exact (otherFaces_boundary e he hfirst hothers).symm)
  refine hs.trans ?_
  have hnat := ConcreteCategory.congr_hom ((reducedSingularHomologyι R k).naturality
    (TopCat.ofHom e)) (reducedBoundaryClass k)
  refine Eq.trans ?_ hnat.symm
  change _ = homologyMap f k (reducedInclusion (boundarySpace k) k (reducedBoundaryClass k))
  rw [reducedBoundaryClass_val, boundaryClass]
  exact (moduleCat_homologyMap_homologyπ f k (boundaryCycle k)).symm

end IndependentOrientation
