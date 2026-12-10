import OrderedLocal.Proof

/-! The fundamental relative class for the pair consisting of the ordered simplex
and its full geometric boundary, with the natural comparison to Euclidean space. -/
noncomputable section
open CategoryTheory AlgebraicTopology
open EmbeddedSurfaces.Geometry EmbeddedSurfaces.Geometry.LocalOrientation
open EmbeddedSurfaces.Geometry.ChartLocalization TauCeti
set_option backward.isDefEq.respectTransparency false
namespace IndependentOrientation.SimplexPair

abbrev pair (n : ℕ) : TopPair := TopPair.ofSubset (X := TopCat.of (Simplex n))
  {s | ∃ i, s.weights i = 0}

/-- Projection to the relative complex kills the full alternating boundary of
the coefficient-one identity simplex. -/
def cycle (k : ℕ) : ((pair (k+1)).singularChainComplex R).cycles (k+1) := by
  let P := pair (k+1)
  let L := P.singularChainComplexShortComplex R
  let x := simplexChain (ContinuousMap.id (Simplex (k+1)))
  refine L.X₃.moduleCatCyclesMk (L.g.f (k+1) x) k (by simp) ?_
  rw [L.g.comm_apply]
  change L.g.f k ((chains (Simplex (k+1))).d (k+1) k x) = 0
  rw [← map_boundaryChain]
  change L.g.f k (L.f.f k (boundaryChain k)) = 0
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, L.zero]
  rfl

theorem cycle_val (k : ℕ) : ((pair (k+1)).singularChainComplex R).iCycles (k+1) (cycle k) =
    ((pair (k+1)).singularChainComplexπ R).f (k+1)
      (simplexChain (ContinuousMap.id (Simplex (k+1)))) := by simp [cycle]

def fundamental (k : ℕ) : (show ModuleCat ℤ from (pair (k+1)).singularHomology R (k+1)) :=
  ((pair (k+1)).singularChainComplex R).homologyπ _ (cycle k)

/-- The pair's reduced connecting homomorphism sends the fundamental class to
the alternating boundary class, including the augmentation kernel in degree zero. -/
theorem boundary_fundamental (k : ℕ) :
    (pair (k+1)).reducedSingularHomologyδ R k (fundamental k) = reducedBoundaryClass k := by
  let P := pair (k+1)
  let L := P.singularChainComplexShortComplex R
  apply (ModuleCat.mono_iff_injective (reducedInclusion (boundarySpace k) k)).mp inferInstance
  rw [reducedBoundaryClass_val]
  refine (ConcreteCategory.congr_hom (P.reducedSingularHomologyδ_comp_ι R k)
    (fundamental k)).trans ?_
  exact (P.shortExact_singularChainComplexShortComplex R).moduleCat_δ_homologyπ
    (k+1) k rfl (cycle k) (simplexChain (ContinuousMap.id (Simplex (k+1))))
    (cycle_val k).symm (boundaryCycle k) (by
      change (chainMap (boundaryInclusion (k+1))).f k
        ((chains (Boundary (k+1))).iCycles k (boundaryCycle k)) = _
      rw [boundaryCycle_val]
      exact map_boundaryChain k)

def signedCoordinate (k : ℕ) : (pair (k+1)).singularHomology R (k+1) ≅ R :=
  have : ContractibleSpace (pair (k+1)).fst := inferInstanceAs (ContractibleSpace (Simplex (k+1)))
  asIso ((pair (k+1)).reducedSingularHomologyδ R k) ≪≫ boundaryCoordinate k

theorem signedCoordinate_fundamental (k : ℕ) :
    (signedCoordinate k).hom (fundamental k) = (1 : ℤ) := by
  change (boundaryCoordinate k).hom ((pair (k+1)).reducedSingularHomologyδ R k (fundamental k)) = _
  rw [boundary_fundamental, boundaryCoordinate_class]

/-- Integer multiples of the identity simplex give every relative class uniquely. -/
theorem fundamental_basis (k : ℕ) :
    Function.Bijective (LinearMap.toSpanSingleton ℤ _ (fundamental k)) := by
  let e := (signedCoordinate k).toLinearEquiv
  let f := LinearMap.toSpanSingleton ℤ _ (fundamental k)
  have hf : e.toLinearMap.comp f = LinearMap.id := LinearMap.ext_ring (by
    change e (f 1) = 1
    rw [show f 1 = _ from LinearMap.toSpanSingleton_apply_one ℤ _ _]
    exact signedCoordinate_fundamental k)
  have h (m : ℤ) : e (f m) = m := LinearMap.congr_fun hf m
  exact ⟨fun a b hab => (h a).symm.trans ((congrArg e hab).trans (h b)),
    fun x => ⟨e x, e.injective (h (e x))⟩⟩

/-- The affine coordinate map defines a map from the simplex pair to the Euclidean local pair. -/
def toEuclidean (n : ℕ) : pair n ⟶ puncture (0 : Fin n → ℝ) :=
  TopPair.ofSubsetMap (TopCat.ofHom (coordinate n)) (fun s hs => (Radial.inclusion n ⟨s,hs⟩).property)

/-- The pair comparison sends the relative identity simplex, with sign preserved,
to the original Euclidean ordered class. -/
theorem map_fundamental (k : ℕ) :
    TopPair.singularHomologyMap (toEuclidean (k+1)) R (k+1) (fundamental k) =
      orderedClass (realChart k) Function.injective_id := by
  let Q := puncture (0 : Fin (k+1) → ℝ)
  have : ContractibleSpace Q.fst := inferInstanceAs (ContractibleSpace (Fin (k+1) → ℝ))
  apply (ModuleCat.mono_iff_injective (Q.reducedSingularHomologyδ R k)).mp inferInstance
  have h := ConcreteCategory.congr_hom (TopPair.reducedSingularHomologyδ_naturality R
    (toEuclidean (k+1)) k) (fundamental k)
  refine h.symm.trans ?_
  change (reducedSingularHomologyFunctor R k).map (TopCat.ofHom (Radial.inclusion (k+1)))
    ((pair (k+1)).reducedSingularHomologyδ R k (fundamental k)) = _
  rw [boundary_fundamental]
  exact (coordinate_boundary_reduced k (reducedBoundaryClass k) (reducedBoundaryClass_val k)).symm

/-- The explicit coordinate pair map induces an isomorphism between top relative
homology and Euclidean local homology in every positive dimension. -/
theorem isIso_toEuclidean (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (toEuclidean (k+1)) R (k+1)) := by
  let P := pair (k+1)
  let Q := puncture (0 : Fin (k+1) → ℝ)
  have : ContractibleSpace P.fst := inferInstanceAs (ContractibleSpace (Simplex (k+1)))
  have : ContractibleSpace Q.fst := inferInstanceAs (ContractibleSpace (Fin (k+1) → ℝ))
  have : IsIso ((reducedSingularHomologyFunctor R k).map (TopPair.Hom.snd (toEuclidean (k+1)))) :=
    Radial.isIso_inclusion (k+1) k
  have : IsIso (TopPair.singularHomologyMap (toEuclidean (k+1)) R (k+1) ≫
      Q.reducedSingularHomologyδ R k) := by
    rw [← TopPair.reducedSingularHomologyδ_naturality]
    exact inferInstanceAs (IsIso (P.reducedSingularHomologyδ R k ≫
      (reducedSingularHomologyFunctor R k).map (TopPair.Hom.snd (toEuclidean (k+1)))))
  exact IsIso.of_isIso_comp_right _ (Q.reducedSingularHomologyδ R k)

end IndependentOrientation.SimplexPair
