import OrderedLocal.ConnectingFace
import OrderedLocal.CoverFaces
import OrderedLocal.Transfer
import Mathlib.Analysis.Convex.Contractible

/-! Integral local orientation in positive dimension. The coordinate used here starts
with the coefficient at the second endpoint and proceeds through signed connecting maps. -/
noncomputable section
open CategoryTheory AlgebraicTopology
open EmbeddedSurfaces.Geometry EmbeddedSurfaces.Geometry.ChartLocalization
open EmbeddedSurfaces.Geometry.LocalOrientation TauCeti
set_option backward.isDefEq.respectTransparency false
namespace IndependentOrientation

/-- The connecting morphism for the boundary with its specified ordered puncture cover. -/
abbrev faceConnecting (k : ℕ) :=
  TopCat.reducedMayerVietorisδ (X := boundarySpace (k+1)) R
    (Cover.isOpen_U (k+1)) (Cover.isOpen_V (k+1)) (Cover.union_eq_univ (k+1)) k

/-- Restriction to the ordered equator is inverted only after passing to the homology
isomorphism supplied by its explicit deformation. -/
def equatorIso (k : ℕ) :=
  (Cover.equatorEquiv (k := k+1)).reducedSingularHomologyIso R k

/-- The positive first facet computes the signed connecting image for every simplex of
dimension at least two. -/
theorem faceConnecting_boundary (k : ℕ) :
    faceConnecting k (boundaryClass (k+1)) = (equatorIso k).hom (reducedBoundaryClass k) :=
  connecting_face _ _ _ (cover_first k) (cover_others k) _ (cover_equator_face k)

/-- On the ordered triangle the ordinary image of the reduced connecting class is the
point at vertex two minus the point at vertex one, in the intersection itself. -/
theorem triangle_connecting :
    reducedInclusion (TopCat.of ↥(Cover.U 1 ∩ Cover.V 1)) 0
      (faceConnecting 0 (boundaryClass 1)) =
    let e := Cover.equator (k := 1)
    let I := TopCat.of ↥(Cover.U 1 ∩ Cover.V 1)
    singularHomology₀Section R (X := I) (e (endpoint 1)) (1 : ℤ) -
    singularHomology₀Section R (X := I) (e (endpoint 0)) (1 : ℤ) := by
  let f := TopCat.ofHom (Cover.equator (k := 1))
  rw [faceConnecting_boundary]
  have h := ConcreteCategory.congr_hom ((reducedSingularHomologyι R 0).naturality f)
    (reducedBoundaryClass 0)
  refine h.trans ?_
  change (((singularHomologyFunctor (ModuleCat ℤ) 0).obj R).map f)
    (reducedInclusion (boundarySpace 0) 0 (reducedBoundaryClass 0)) = _
  rw [reducedBoundaryClass_val, interval_class, map_sub]
  exact congrArg₂ (· - ·)
    (ConcreteCategory.congr_hom (singularHomology₀Section_naturality R f (endpoint 1)) (1 : ℤ))
    (ConcreteCategory.congr_hom (singularHomology₀Section_naturality R f (endpoint 0)) (1 : ℤ))

/-- Signed integer coordinate on the reduced boundary group. -/
def boundaryCoordinate : (k : ℕ) → reducedH (boundarySpace k) k ≅ R
  | 0 => asIso endpointCoordinate
  | k+1 => ((reducedSingularHomologySuccIso R k).app (boundarySpace (k+1))) ≪≫
      asIso (faceConnecting k) ≪≫ (equatorIso k).symm ≪≫ boundaryCoordinate k

theorem boundaryCoordinate_class (k : ℕ) :
    (boundaryCoordinate k).hom (reducedBoundaryClass k) = (1 : ℤ) := by
  induction k with
  | zero => exact endpointCoordinate_boundary
  | succ k ih =>
    change (boundaryCoordinate k).hom ((equatorIso k).inv (faceConnecting k
      (reducedInclusion (boundarySpace (k+1)) (k+1) (reducedBoundaryClass (k+1))))) = _
    rw [reducedBoundaryClass_val, faceConnecting_boundary]
    exact (congrArg (fun x => (boundaryCoordinate k).hom x)
      (ConcreteCategory.congr_hom (equatorIso k).hom_inv_id (reducedBoundaryClass k))).trans ih

/-- Radial comparison uses exactly the centered affine coordinates of the given chart. -/
def localCoordinate (k : ℕ) : localH (0 : Fin (k+1) → ℝ) (k+1) ≅ R :=
  have : ContractibleSpace (puncture (0 : Fin (k+1) → ℝ)).fst :=
    inferInstanceAs (ContractibleSpace (Fin (k+1) → ℝ))
  asIso ((puncture (0 : Fin (k+1) → ℝ)).reducedSingularHomologyδ R k) ≪≫
    ((Radial.equivalence (k+1)).reducedSingularHomologyIso R k).symm ≪≫ boundaryCoordinate k

theorem localCoordinate_class (k : ℕ) :
    (localCoordinate k).hom (orderedClass (realChart k) Function.injective_id) = (1 : ℤ) := by
  let e := (Radial.equivalence (k+1)).reducedSingularHomologyIso R k
  change (boundaryCoordinate k).hom (e.inv
    ((puncture (0 : Fin (k+1) → ℝ)).reducedSingularHomologyδ R k (orderedClass (realChart k) Function.injective_id))) = _
  rw [coordinate_boundary_reduced k (reducedBoundaryClass k) (reducedBoundaryClass_val k)]
  exact (congrArg (fun x => (boundaryCoordinate k).hom x)
    (ConcreteCategory.congr_hom e.hom_inv_id (reducedBoundaryClass k))).trans (boundaryCoordinate_class k)

/-- Arbitrary integral coefficients retain their sign, including zero and minus one. -/
theorem localCoordinate_multiple (k : ℕ) (m : ℤ) :
    (localCoordinate k).hom (m • orderedClass (realChart k) Function.injective_id) = m := by
  rw [map_zsmul, localCoordinate_class, zsmul_eq_mul, mul_one]
  rfl

/-- The ordered affine simplex generates local integral homology in every positive dimension. -/
theorem euclideanBasis (k : ℕ) :
    Function.Bijective (LinearMap.toSpanSingleton ℤ _
      (orderedClass (ContinuousMap.id (Fin (k+1) → ℝ)) Function.injective_id)) := by
  let e := (localCoordinate k).toLinearEquiv
  have he (m : ℤ) : e (LinearMap.toSpanSingleton ℤ _
      (orderedClass (realChart k) Function.injective_id) m) = m := by
    let g := LinearMap.toSpanSingleton ℤ _ (orderedClass (realChart k) Function.injective_id)
    have h : e.toLinearMap.comp g = LinearMap.id := LinearMap.ext_ring (by
      change e (g 1) = 1
      rw [show g 1 = _ from LinearMap.toSpanSingleton_apply_one ℤ _ _]
      exact localCoordinate_class k)
    exact LinearMap.congr_fun h m
  exact ⟨fun a b h => (he a).symm.trans ((congrArg e h).trans (he b)),
    fun x => ⟨e x, e.injective (he (e x))⟩⟩

end IndependentOrientation
