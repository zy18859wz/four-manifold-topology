import PositiveChartLocalization
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct
import TauCeti.AlgebraicTopology.Singular.Relative

/-! The boundary of the coefficient-one simplex in the ordered barycentric model. -/

noncomputable section

open CategoryTheory Convexity
open EmbeddedSurfaces.Geometry

set_option backward.isDefEq.respectTransparency false
namespace IndependentOrientation

/-- The boundary is the subspace having at least one zero barycentric coordinate. -/
abbrev Boundary (n : ℕ) := {s : Simplex n // ∃ i, s.weights i = 0}

def boundaryInclusion (n : ℕ) : C(Boundary n, Simplex n) := ⟨Subtype.val, continuous_subtype_val⟩

/-- Omitting vertex `i` inserts zero in coordinate `i`. -/
def boundaryFace {k : ℕ} (i : Fin (k + 2)) : C(Simplex k, Boundary (k+1)) :=
  ⟨fun s => ⟨s.map i.succAbove, i, StdSimplex.weights_map_succAbove_self i s⟩,
    (StdSimplex.continuous_map ℝ i.succAbove).subtype_mk _⟩

theorem boundaryFace_vertex {k : ℕ} (i : Fin (k+2)) (j : Fin (k+1)) :
    (boundaryFace i (StdSimplex.single j)).val = StdSimplex.single (i.succAbove j) :=
  StdSimplex.map_single _ _

/-- The alternating face sum, before including the boundary in the simplex. -/
def boundaryChain (k : ℕ) : (chains (Boundary (k+1))).X k :=
  ∑ i : Fin (k+2), ((-1 : ℤ) ^ i.val) • simplexChain (boundaryFace i)

abbrev chainMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X,Y)) :=
  (TauCeti.singularChains ℤ).map (TopCat.ofHom g)

/-- Naturality of a single coefficient-one simplex, with parameter space `Simplex k`. -/
theorem chainMap_simplex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X,Y)) {k : ℕ} (f : C(Simplex k, X)) :
    (chainMap g).f k (simplexChain f) = simplexChain (g.comp f) := by
  exact TauCeti.singularChains_map_f_simplexChain (TopCat.ofHom g) _ (1 : ℤ)

/-- The chain differential uses the increasing face parametrizations of our geometric model. -/
theorem d_simplex {Y : Type} [TopologicalSpace Y] {k : ℕ} (f : C(Simplex (k+1), Y)) :
    (chains Y).d (k+1) k (simplexChain f) =
      ∑ i : Fin (k+2), ((-1 : ℤ)^i.val) •
        simplexChain ((f.comp (boundaryInclusion (k+1))).comp (boundaryFace i)) := by
  exact TauCeti.singularChains_d_simplexChain _ (1 : ℤ)

/-- Inclusion of the geometric boundary carries its alternating sum to the boundary of the
identity simplex. -/
theorem map_boundaryChain (k : ℕ) :
    (chainMap (boundaryInclusion (k+1))).f k (boundaryChain k) =
      (chains (Simplex (k+1))).d (k+1) k (simplexChain (ContinuousMap.id _)) := by
  rw [boundaryChain, map_sum, d_simplex]
  simp only [map_zsmul, chainMap_simplex]
  rfl

/-- Injectivity is preserved on integral chains since singular chains are free on simplices. -/
theorem chainMap_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X,Y)) (hg : Function.Injective g) (k : ℕ) :
    Function.Injective ((chainMap g).f k) := by
  have : Mono (TopCat.ofHom g) := (TopCat.mono_iff_injective _).mpr hg
  have : Mono (TopCat.toSSet.map (TopCat.ofHom g)) := Functor.map_mono _ _
  apply (ModuleCat.mono_iff_injective _).mp
  change Mono ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g))
    (ModuleCat.of ℤ ℤ)).f k)
  infer_instance

/-- The vanishing of the second boundary in the simplex reflects back into the boundary
subspace, because inclusion is injective in every chain degree. -/
theorem d_boundaryChain (k : ℕ) (j : ℕ) :
    (chains (Boundary (k+1))).d k j (boundaryChain k) = 0 := by
  apply chainMap_injective (boundaryInclusion (k+1)) Subtype.val_injective j
  rw [map_zero]
  calc
    _ = (chains (Simplex (k+1))).d k j
        ((chainMap (boundaryInclusion (k+1))).f k (boundaryChain k)) :=
      ((chainMap (boundaryInclusion (k+1))).comm_apply k j (boundaryChain k)).symm
    _ = _ := by rw [map_boundaryChain, HomologicalComplex.d_comp_d_apply]

/-- The ordered boundary cycle, including degree zero when the simplex is a segment. -/
def boundaryCycle (k : ℕ) : (chains (Boundary (k+1))).cycles k :=
  (chains _).moduleCatCyclesMk (boundaryChain k) _ rfl (d_boundaryChain k _)

@[simp]
theorem boundaryCycle_val (k : ℕ) :
    (chains _).iCycles k (boundaryCycle k) = boundaryChain k := by simp [boundaryCycle]

def boundaryClass (k : ℕ) : (chains (Boundary (k+1))).homology k :=
  (chains _).homologyπ k (boundaryCycle k)

/-- The vertex opposite the omitted vertex on the boundary of the interval. -/
def intervalVertex (i : Fin 2) : Boundary 1 :=
  ⟨StdSimplex.single i, 1-i, by
    fin_cases i <;> norm_num [StdSimplex.weights_single, Finsupp.single_apply]⟩

/-- A singular simplex in degree zero is the point chain at its value. -/
theorem zeroSimplex_eq_point {X : Type} [TopologicalSpace X] (p : C(Simplex 0,X)) :
    simplexChain p = TauCeti.pointChain (X := TopCat.of X) ℤ (p (StdSimplex.single 0)) := by
  apply congrArg (fun s => TauCeti.simplexChain (X := TopCat.of X) s (1 : ℤ))
  apply ((TopCat.of X).toSSetObjEquiv _).injective
  ext t
  change p t = p (StdSimplex.single 0)
  exact congrArg p (Subsingleton.elim _ _)

/-- In chains on the two endpoints the alternating boundary is the positive endpoint minus
the negative endpoint. -/
theorem boundaryChain_interval :
    boundaryChain 0 =
      TauCeti.pointChain (X := TopCat.of (Boundary 1)) ℤ (intervalVertex 1) -
      TauCeti.pointChain (X := TopCat.of (Boundary 1)) ℤ (intervalVertex 0) := by
  rw [boundaryChain, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_zsmul,
    ← sub_eq_add_neg, zeroSimplex_eq_point]
  have hv (i : Fin 2) : boundaryFace i (StdSimplex.single 0) = intervalVertex (1-i) := by
    apply Subtype.ext
    rw [boundaryFace_vertex]
    fin_cases i <;> rfl
  rw [hv, hv]
  rfl

theorem boundaryChain_interval_augment :
    TauCeti.singularAugment ℤ (TopCat.of (Boundary 1)) (boundaryChain 0) = 0 := by
  rw [boundaryChain_interval, map_sub]
  simp [TauCeti.pointChain]

end IndependentOrientation
