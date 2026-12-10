import KnotMeridionalInput

/-! External geometric inputs on *classical knot exteriors*. The volume
of the source and target and their compact cores are fixed before an
injective homomorphism or a comparison cover is considered. -/
noncomputable section
open Set Function CategoryTheory Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.KnotChoice
open Rim Seed
variable {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
local notation "Λ" => LaurentPolynomial ℤ

structure CompactCore (K : Covered o₁ o₃) where
  space : TopCat.{0}
  boundary : Set space
  boundary_closed : IsClosed boundary
  compact : CompactSpace space
  hausdorff : T2Space space
  boundaryTorus : boundary ≃ₜ (Circle × Circle)
  interiorModel : (boundaryᶜ : Set space) ≃ₜ OpenComplement K.knot.val
  interiorLoops : ∀ x : (boundaryᶜ : Set space),
    Bijective (RimIncidence.onLoops (⟨Subtype.val,continuous_subtype_val⟩ : C((boundaryᶜ : Set space),space)) x)
  fundamental : KnotCoverDegree.H₃ (TopPair.ofSubset (X:=space) boundary)

abbrev CompactCore.pair {A : Covered o₁ o₃} (M : CompactCore A) := TopPair.ofSubset (X:=M.space) M.boundary

/-- Include the actual open knot exterior into the specified compact core. -/
def CompactCore.intoCore {A : Covered o₁ o₃} (M : CompactCore A) : C(OpenComplement A.knot.val,M.space) :=
  ⟨fun x => (M.interiorModel.symm x).val,continuous_subtype_val.comp M.interiorModel.symm.continuous⟩

/-- A peripheral lift with a boundary of nonzero degree in a single
compact torus component. The full preimage boundary may be disconnected. -/
structure CuspLift {A B : Covered o₁ o₃} (M : CompactCore A) (N : CompactCore B) (f : A.group→*B.group) where
  lift : KnotCoverDegree.Lift M.pair N.space f
  fullPreimage : Set.range (fun x => lift.coverPair.map x) = lift.projection ⁻¹' N.boundary
  access : Path (N.intoCore B.base) (lift.projection (TopPair.Hom.fst lift.lift (M.intoCore A.base)))
  subgroupCover : (mapBasedLoops lift.projection (.mk access)).range =
    ((RimIncidence.onLoops N.intoCore B.base).comp f).range
  onGroups : ∀ x : A.group,
    mapBasedLoops (lift.projection.comp (TopPair.Hom.fst lift.lift).hom) (.mk access)
      (RimIncidence.onLoops M.intoCore A.base x) = RimIncidence.onLoops N.intoCore B.base (f x)
  torusMap : M.pair.snd ⟶ TopCat.of (Circle × Circle)
  inclusion : TopCat.of (Circle × Circle) ⟶ lift.coverPair.snd
  back : lift.coverPair.snd ⟶ TopCat.of (Circle × Circle)
  factor : TopPair.Hom.snd lift.lift=torusMap ≫ inclusion
  retract : inclusion ≫ back=𝟙 _
  degree : SSet.homologyMap (TopCat.toSSet.map torusMap) (ModuleCat.of ℤ ℤ) 2
    (M.pair.singularHomologyδ (ModuleCat.of ℤ ℤ) 3 2 (by decide) M.fundamental)≠0

/-- Peripheral realization, noncompact top relative homology, and volume
rigidity and multiplicativity in finite covers. The local laws quantify
over knots, monomorphisms and lifted compact cores before selecting a family. -/
structure HyperbolicCoverLaws (hyperbolic : ClassicalKnot→Prop) (vol : ClassicalKnot→ℝ)
    (o₁ : Orientation 1 (StandardSphere 1)) (o₃ : Orientation 3 (StandardSphere 3)) where
  core : ∀ A : Covered o₁ o₃,hyperbolic A.knot→CompactCore A
  positive : ∀ A : Covered o₁ o₃,hyperbolic A.knot→0<vol A.knot
  lift : ∀ (A B : Covered o₁ o₃) (a : hyperbolic A.knot) (b : hyperbolic B.knot) (f : A.group→*B.group),Injective f →
    CuspLift (core A a) (core B b) f
  noncompact : ∀ (A B : Covered o₁ o₃) (a : hyperbolic A.knot) (b : hyperbolic B.knot) (f : A.group →* B.group) (i : Injective f),let L:=(lift A B a b f i).lift
    ¬CompactSpace L.coverPair.fst → Subsingleton (KnotCoverDegree.H₃ L.coverPair)
  finiteCover : ∀ (A B : Covered o₁ o₃) (_a : hyperbolic A.knot) (_b : hyperbolic B.knot) (f : A.group→*B.group),
    Injective f → f.range.FiniteIndex → vol A.knot=(f.range.index:ℝ)*vol B.knot

theorem HyperbolicCoverLaws.comparison {H : ClassicalKnot→Prop} {v : ClassicalKnot→ℝ} (laws : HyperbolicCoverLaws H v o₁ o₃)
    (A B : Covered o₁ o₃) (a : H A.knot) (b : H B.knot) (larger : v A.knot<v B.knot) :
    Nonempty (ForeignVolumeSeed.Comparison A.group B.group) := by
  let M:=laws.core A a
  let N:=laws.core B b
  let := N.hausdorff
  refine ⟨⟨M.pair,N.space,inferInstance,M.fundamental,v A.knot,v B.knot,laws.positive B b,larger,?_⟩⟩
  intro f i
  let L:=laws.lift A B a b f i
  refine ⟨L.lift,?_,laws.noncompact A B a b f i,fun fin=>⟨v A.knot,rfl,laws.finiteCover A B a b f i fin⟩⟩
  exact KnotCoverDegree.component_degree L.lift.lift M.fundamental _ L.torusMap L.inclusion L.back L.factor L.retract L.degree

/-- Knot-theoretic premises used independently of embedded surfaces in
four dimensions. Geometric straightening may change the representative. -/
structure ClassicalInputs (o₁ : Orientation 1 (StandardSphere 1)) (o₃ : Orientation 3 (StandardSphere 3)) where
  duality : MeridianAbelianization o₁ o₃
  hyperbolic : ClassicalKnot→Prop
  volume : ClassicalKnot→ℝ
  seifert : Covered o₁ o₃→Seifert.Form→Prop
  forms : ∀ J,∃ V,seifert J V
  presentation : ∀ J V,seifert J V → Nonempty (J.cover.AlexanderModule ≃ₗ[Λ] Presented V.pairing)
  friedl : ∀ J V,seifert J V → ¬Subsingleton J.cover.AlexanderModule →
    ∃ A W,hyperbolic A.knot ∧ seifert A W ∧ Seifert.SEquivalent W V
  kalfagianni : ∀ h:ℝ,∃ J V,hyperbolic J.knot ∧ h<volume J.knot ∧ seifert J V ∧ IsUnit (matrix V.pairing).det
  rigidity : ∀ A B : Covered o₁ o₃,hyperbolic A.knot → hyperbolic B.knot →
    Nonempty (A.group ≃* B.group) → volume A.knot=volume B.knot
  straight : ∀ A : Covered o₁ o₃,hyperbolic A.knot →
    ∃ m : OrientedLongModel A,OrientedCap.IncompressiblePeriphery m.representative
  groupFacts : ∀ A : Covered o₁ o₃,hyperbolic A.knot → HyperbolicGroupFacts A.group
  covers : HyperbolicCoverLaws hyperbolic volume o₁ o₃

end EmbeddedSurfaces.Geometry.KnotChoice
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.HyperbolicCoverLaws.comparison
