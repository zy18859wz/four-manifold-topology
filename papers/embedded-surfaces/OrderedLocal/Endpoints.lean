import VIIISimplexGeometry
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.Topology.PathComponent

/-! The intrinsic positive coordinate on the reduced homology of a two-point space. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits Convexity AlgebraicTopology
open EmbeddedSurfaces.Geometry EmbeddedSurfaces.Geometry.ChartLocalization
open TauCeti
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace IndependentOrientation

/-- Coefficient of the path component containing the marked point in ordinary zeroth homology. -/
def componentCoefficient {X : TopCat.{0}} (p : X) :
    ((singularHomologyFunctor (ModuleCat ℤ) 0).obj R).obj X ⟶ R := by
  classical
  exact singularHomology₀Desc R
    (fun x ↦ if ZerothHomotopy.mk x = ZerothHomotopy.mk p then 𝟙 R else 0)
    (fun _ _ γ ↦ by rw [ZerothHomotopy.sound γ])

@[simp] theorem point_coefficient {X : TopCat.{0}} (p x : X) :
    singularHomology₀Section R x ≫ componentCoefficient p =
      (if ZerothHomotopy.mk x = ZerothHomotopy.mk p then 𝟙 R else 0) := by
  classical
  exact singularHomology₀Section_singularHomology₀Desc _ _ _ _

/-- An ordered pair of points gives a signed basis whenever its two components exhaust the
space. The coefficient is evaluated in ordinary homology by inclusion of the reduced kernel. -/
theorem isIso_componentCoefficient {X : TopCat.{0}} (p q : X)
    (hne : ZerothHomotopy.mk q ≠ ZerothHomotopy.mk p)
    (hall : ∀ c : ZerothHomotopy X, c = .mk p ∨ c = .mk q) :
    IsIso ((reducedSingularHomologyι R 0).app X ≫ componentCoefficient q) := by
  classical
  let J := {c : ZerothHomotopy X // c ≠ .mk p}
  let j : J := ⟨.mk q, hne⟩
  letI : Unique J := ⟨⟨j⟩, fun a ↦ Subtype.ext ((hall a.val).resolve_left a.property)⟩
  let e := reducedSingularHomology₀Iso R p
  let u := coproductUniqueIso (fun _ : J ↦ R)
  have hj : (Sigma.ι (fun _ : J ↦ R) j) = u.inv := by
    simp [u, Subsingleton.elim j (default : J)]
  have h : u.inv ≫ e.inv ≫ (reducedSingularHomologyι R 0).app X ≫ componentCoefficient q = 𝟙 R := by
    rw [← hj, ← Category.assoc, ← Category.assoc]
    rw [Category.assoc (Sigma.ι _ j), ι_reducedSingularHomology₀Iso_inv_ι R p q hne]
    simp [Preadditive.sub_comp, Ne.symm hne]
  have h' : (reducedSingularHomologyι R 0).app X ≫ componentCoefficient q = e.hom ≫ u.hom := by
    apply (cancel_epi e.inv).1
    apply (cancel_epi u.inv).1
    simpa only [Iso.inv_hom_id_assoc, Iso.inv_hom_id] using h
  rw [h']
  infer_instance

/-- The class of a singleton singular zero-simplex in the component convention. -/
theorem point_cycle_class {X : TopCat.{0}} (x : X) :
    (chains X).homologyπ 0 ((chains X).cycles₀Iso.inv (pointChain ℤ x)) =
      singularHomology₀Section R x (1 : ℤ) := by
  exact ConcreteCategory.congr_hom
    (SSet.ιChainComplex_cycles₀Iso_inv_homologyπ R (TopCat.toSSetObj₀Equiv.symm x)) (1 : ℤ)

end IndependentOrientation
