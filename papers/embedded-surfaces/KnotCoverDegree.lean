import TauCeti.AlgebraicTopology.Singular.Relative
import MeridianVIIBoundaryClass
import Mathlib.Topology.Covering.Basic
import Mathlib.GroupTheory.Index

/-! Relative fundamental classes constrain injections of one-cusp knot groups.
The geometric hypotheses refer to the map of pairs into the subgroup cover,
its boundary degree, and ordinary homology of noncompact manifolds. -/
noncomputable section
open CategoryTheory Function Set
namespace EmbeddedSurfaces.KnotCoverDegree
local notation "R" => ModuleCat.of ℤ ℤ
abbrev H₃ (P : TopPair.{0}) : ModuleCat.{0} ℤ := P.singularHomology R 3
abbrev boundaryDegree {P Q : TopPair.{0}} (f : P ⟶ Q) (z : H₃ P) :=
  SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) R 2 (P.singularHomologyδ R 3 2 (by decide) z)

/-- A nonzero degree in a single lifted torus is visible in the full
boundary, as soon as the inclusion of that boundary component has a retraction. -/
theorem component_degree {P Q : TopPair.{0}} (f : P ⟶ Q) (z : H₃ P)
    (T : TopCat.{0}) (torusMap : P.snd ⟶ T) (component : T ⟶ Q.snd) (back : Q.snd ⟶ T)
    (factor : TopPair.Hom.snd f=torusMap ≫ component) (retract : component ≫ back=𝟙 T)
    (degree : SSet.homologyMap (TopCat.toSSet.map torusMap) R 2 (P.singularHomologyδ R 3 2 (by decide) z)≠0) :
    boundaryDegree f z≠0 := by
  have eqn : TopPair.Hom.snd f ≫ back=torusMap := by rw [factor,Category.assoc,retract,Category.comp_id]
  have hom := congrArg (fun e => SSet.homologyMap (TopCat.toSSet.map e) R 2) eqn
  rw [Functor.map_comp,SSet.homologyMap_comp] at hom
  intro zero
  apply degree
  have val := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hom) (P.singularHomologyδ R 3 2 (by decide) z)
  change SSet.homologyMap (TopCat.toSSet.map back) R 2 (boundaryDegree f z) = _ at val
  exact val.symm.trans ((congrArg _ zero).trans (map_zero _))

theorem relative_nonzero {P Q : TopPair.{0}} (f : P ⟶ Q) (z : H₃ P)
    (h : boundaryDegree f z≠0) : TopPair.singularHomologyMap f R 3 z≠0 := by
  intro zero
  have sq := TopPair.singularHomologyδ_naturality R f 3 2
  have val := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom sq) z
  change boundaryDegree f z=(Q.singularHomologyδ R 3 2 (by decide)) (TopPair.singularHomologyMap f R 3 z) at val
  exact h (val.trans ((congrArg _ zero).trans (map_zero _)))

theorem finite_fiber {P Q : TopPair.{0}} (f : P ⟶ Q) (z : H₃ P)
    (h : boundaryDegree f z≠0)
    (vanish : ¬CompactSpace Q.fst → Subsingleton (H₃ Q))
    {M : Type} [TopologicalSpace M] [T1Space M] (π : C(Q.fst,M)) (cov : IsCoveringMap π) (x : M) :
    Finite (π ⁻¹' {x}) := by
  haveI : CompactSpace Q.fst := by
    by_contra nc
    haveI := vanish nc
    exact relative_nonzero f z h (Subsingleton.elim _ _)
  haveI : CompactSpace (π ⁻¹' {x}) := isCompact_iff_compactSpace.mp (isClosed_singleton.preimage π.continuous).isCompact
  haveI : DiscreteTopology (π ⁻¹' {x}) := (cov x).discreteTopology_fiber
  exact finite_of_compact_of_discrete

variable {K F : Type} [Group K] [Group F]
/-- Classical input for an injective homomorphism of the two exterior
groups. The boundary class is taken in the full boundary of the actual
cover. Sheet number is identified with the corresponding coset set. -/
structure Lift (P : TopPair.{0}) (M : TopCat.{0}) (f : K →* F) where
  coverPair : TopPair.{0}
  lift : P ⟶ coverPair
  projection : C(coverPair.fst,M)
  covering : IsCoveringMap projection
  point : M
  sheets : (projection ⁻¹' {point}) ≃ (F ⧸ f.range)

theorem finite_index {P : TopPair.{0}} {M : TopCat.{0}} [T1Space M] {f : K →* F}
    (L : Lift P M f) (z : H₃ P) (nonzero : boundaryDegree L.lift z≠0)
    (noncompact : ¬CompactSpace L.coverPair.fst → Subsingleton (H₃ L.coverPair)) :
    f.range.FiniteIndex := by
  haveI := finite_fiber L.lift z nonzero noncompact L.projection L.covering L.point
  haveI : Finite (F ⧸ f.range) := Finite.of_equiv _ L.sheets
  exact Subgroup.finiteIndex_of_finite_quotient

/-- If the chosen finite cover has the source volume, the source volume
is at least the target volume. With a strictly larger target, every
candidate injective homomorphism is excluded. -/
theorem no_embedding (P : TopPair.{0}) (M : TopCat.{0}) [T1Space M]
    (z : H₃ P) (vK vF : ℝ) (vpos : 0<vF) (larger : vK<vF)
    (realize : ∀ f : K →* F, Injective f → ∃ L : Lift P M f,
      boundaryDegree L.lift z≠0 ∧
      (¬CompactSpace L.coverPair.fst → Subsingleton (H₃ L.coverPair)) ∧
      (f.range.FiniteIndex → vK=(f.range.index:ℝ)*vF)) : ¬∃ f : K →* F, Injective f := by
  rintro ⟨f,hi⟩
  obtain ⟨L,b,van,vol⟩ := realize f hi
  haveI := finite_index L z b van
  have idx : 1 ≤ f.range.index := Nat.one_le_iff_ne_zero.mpr (Subgroup.FiniteIndex.index_ne_zero)
  have vi : (1:ℝ) ≤ f.range.index := by exact_mod_cast idx
  have ge := mul_le_mul_of_nonneg_right vi vpos.le
  rw [one_mul,←vol inferInstance] at ge
  exact (not_lt_of_ge ge) larger

end EmbeddedSurfaces.KnotCoverDegree
#print axioms EmbeddedSurfaces.KnotCoverDegree.relative_nonzero
#print axioms EmbeddedSurfaces.KnotCoverDegree.finite_fiber
#print axioms EmbeddedSurfaces.KnotCoverDegree.finite_index
#print axioms EmbeddedSurfaces.KnotCoverDegree.no_embedding

#print axioms EmbeddedSurfaces.KnotCoverDegree.component_degree
