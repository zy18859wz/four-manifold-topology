import VIIIHyperbolicIndex
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Half lives, half dies for a rational singular pair. The inputs are
the two duality isomorphisms, together with naturality of the boundary
map. Exactness at the boundary and the dimension identity are proved. -/
noncomputable section
open Function CategoryTheory LinearMap Module
namespace EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex

private theorem half_of_adjoint {V W Z : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module ℚ V] [Module ℚ W] [Module ℚ Z] [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    (i : V →ₗ[ℚ] W) (d : Z →ₗ[ℚ] V) (exact : d.range = i.ker)
    (onBoundary : V ≃ₗ[ℚ] Module.Dual ℚ V) (onCore : Z ≃ₗ[ℚ] Module.Dual ℚ W)
    (natural : onBoundary.toLinearMap.comp d = i.dualMap.comp onCore.toLinearMap) :
    finrank ℚ i.ker = finrank ℚ i.range := by
  rw [←exact, ← i.finrank_range_dualMap_eq_finrank_range]
  calc
    finrank ℚ d.range = finrank ℚ ((onBoundary.toLinearMap.comp d).range) := by
      rw [LinearMap.range_comp, onBoundary.finrank_map_eq]
    _ = finrank ℚ (i.dualMap.comp onCore.toLinearMap).range := by rw [natural]
    _ = _ := by rw [LinearMap.range_comp_of_range_eq_top _ onCore.range]

abbrev H1q (X : TopCat.{0}) : ModuleCat.{0} ℚ := (TopCat.toSSet.obj X).homology (ModuleCat.of ℚ ℚ) 1
abbrev H2rel (P : TopPair.{0}) : ModuleCat.{0} ℚ := P.singularHomology (ModuleCat.of ℚ ℚ) 2
abbrev inc (P : TopPair.{0}) : H1q P.snd →ₗ[ℚ] H1q P.fst :=
  (SSet.homologyMap (TopCat.toSSet.map P.map) (ModuleCat.of ℚ ℚ) 1).hom
abbrev delta (P : TopPair.{0}) : H2rel P →ₗ[ℚ] H1q P.snd :=
  (P.singularHomologyδ (ModuleCat.of ℚ ℚ) 2 1).hom

/-- The ranks of the kernel and image of the inclusion of the boundary
agree. The statement is attached to the actual map of singular homology. -/
theorem half_lives (P : TopPair.{0}) [FiniteDimensional ℚ (H1q P.snd)] [FiniteDimensional ℚ (H1q P.fst)]
    (onBoundary : H1q P.snd ≃ₗ[ℚ] Module.Dual ℚ (H1q P.snd))
    (onCore : H2rel P ≃ₗ[ℚ] Module.Dual ℚ (H1q P.fst))
    (natural : onBoundary.toLinearMap.comp (delta P) = (inc P).dualMap.comp onCore.toLinearMap) :
    finrank ℚ (inc P).ker = finrank ℚ (inc P).range := by
  exact half_of_adjoint (inc P) (delta P)
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      (P.singularHomology_exact_subspace (ModuleCat.of ℚ ℚ) 2 1))
    onBoundary onCore natural

/-- A component with boundary H₁ rank at least four forces first Betti
number at least two for the core. -/
theorem core_rank (P : TopPair.{0}) [FiniteDimensional ℚ (H1q P.snd)] [FiniteDimensional ℚ (H1q P.fst)]
    (onBoundary : H1q P.snd ≃ₗ[ℚ] Module.Dual ℚ (H1q P.snd))
    (onCore : H2rel P ≃ₗ[ℚ] Module.Dual ℚ (H1q P.fst))
    (natural : onBoundary.toLinearMap.comp (delta P) = (inc P).dualMap.comp onCore.toLinearMap)
    (big : 4 ≤ finrank ℚ (H1q P.snd)) : 2 ≤ finrank ℚ (H1q P.fst) := by
  have h := half_lives P onBoundary onCore natural
  have sum := (inc P).finrank_range_add_finrank_ker
  have le := Submodule.finrank_le (inc P).range
  omega

/-- An embedded boundary component with a retraction splits off its
ordinary first homology. The retraction exists, for example, for a clopen
boundary component of a compact core. -/
theorem big_component (P : TopPair.{0}) (C : TopCat.{0}) [FiniteDimensional ℚ (H1q P.snd)]
    (j : C ⟶ P.snd) (p : P.snd ⟶ C) (split : j ≫ p = 𝟙 C)
    (rank : 4 ≤ finrank ℚ (H1q C)) : 4 ≤ finrank ℚ (H1q P.snd) := by
  let F (a : C ⟶ P.snd) := (SSet.homologyMap (TopCat.toSSet.map a) (ModuleCat.of ℚ ℚ) 1).hom
  have eqn := congrArg (fun a => SSet.homologyMap (TopCat.toSSet.map a) (ModuleCat.of ℚ ℚ) 1) split
  rw [Functor.map_comp, SSet.homologyMap_comp, TopCat.toSSet.map_id, SSet.homologyMap_id] at eqn
  have inj : Injective (F j) := by
    intro a b h
    have left (t : H1q C) := congrArg (fun f => ModuleCat.Hom.hom f t) eqn
    exact (left a).symm.trans ((congrArg (SSet.homologyMap (TopCat.toSSet.map p)
      (ModuleCat.of ℚ ℚ) 1) h).trans (left b))
  exact rank.trans (LinearMap.finrank_le_finrank_of_injective inj)

/-- Finite-cover multiplicativity already gives volume rigidity for
isomorphic groups: the image of an isomorphism has index one. -/
theorem Laws.rigidity {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
    {h : ClassicalKnot → Prop} {v : ClassicalKnot → ℝ} (laws : Laws h v o₁ o₃)
    (A B : Covered o₁ o₃) (a : h A.knot) (b : h B.knot) (iso : Nonempty (A.group ≃* B.group)) :
    v A.knot = v B.knot := by
  obtain ⟨e⟩ := iso
  have top : e.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr e.surjective
  have fin : e.toMonoidHom.range.FiniteIndex := by rw [top]; infer_instance
  simpa [top] using laws.finiteCover A B a b e.toMonoidHom e.injective fin

end EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex.half_lives
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex.core_rank
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex.big_component
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicIndex.Laws.rigidity
