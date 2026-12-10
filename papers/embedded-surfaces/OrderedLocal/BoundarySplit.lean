import OrderedLocal.Boundary

/-! Signed integral chain decomposition associated with the first facet of an ordered simplex. -/

noncomputable section

open CategoryTheory Convexity
open EmbeddedSurfaces.Geometry
set_option backward.isDefEq.respectTransparency false

namespace IndependentOrientation

theorem chainMap_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y,Z)) (f : C(X,Y)) (k : ℕ) (x : (chains X).X k) :
    (chainMap g).f k ((chainMap f).f k x) = (chainMap (g.comp f)).f k x := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← Functor.map_comp]
  rfl

variable {k : ℕ} {U V : Set (Boundary (k+2))}

/-- The ordered face opposite vertex zero, regarded as a simplex in the first open set. -/
def firstFace (h : ∀ x, boundaryFace (0 : Fin (k+3)) x ∈ U) : C(Simplex (k+1), U) :=
  ⟨fun x => ⟨boundaryFace 0 x, h x⟩, (boundaryFace 0).continuous.subtype_mk _⟩

/-- The signed sum of all the other faces, taken in the second open set. -/
def otherFaces (h : ∀ (i : Fin (k+2)) x, boundaryFace i.succ x ∈ V) :
    (chains V).X (k+1) :=
  ∑ i : Fin (k+2), ((-1 : ℤ)^i.succ.val) • simplexChain
    (⟨fun x => ⟨boundaryFace i.succ x, h i x⟩,
      (boundaryFace i.succ).continuous.subtype_mk _⟩ : C(Simplex (k+1), V))

/-- The alternating boundary is the sum of the first face in `U` and the remaining faces in
`V`, including their original signs. -/
theorem boundary_decomposition
    (hU : ∀ x, boundaryFace (0 : Fin (k+3)) x ∈ U)
    (hV : ∀ (i : Fin (k+2)) x, boundaryFace i.succ x ∈ V) :
    (chainMap (ContinuousMap.subtypeVal U)).f (k+1) (simplexChain (firstFace hU)) +
    (chainMap (ContinuousMap.subtypeVal V)).f (k+1) (otherFaces hV) = boundaryChain (k+1) := by
  rw [boundaryChain, Fin.sum_univ_succ, otherFaces, map_sum]
  simp only [Fin.val_zero, pow_zero, one_smul, map_zsmul, chainMap_simplex]
  rfl

variable (eqr : C(Boundary (k+1), ↥(U ∩ V)))
    (heqr : ∀ x, (eqr x).val = boundaryFace (0 : Fin (k+3)) x.val)

include heqr

/-- In the first cover member the intersection cycle pushed forward along the equator
is the differential of the positive first face. -/
theorem firstFace_boundary (hU : ∀ x, boundaryFace (0 : Fin (k+3)) x ∈ U) :
    (chainMap (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))).f k
        ((chainMap eqr).f k (boundaryChain k)) =
      (chains U).d (k+1) k (simplexChain (firstFace hU)) := by
  rw [chainMap_comp_apply, boundaryChain, map_sum, d_simplex]
  simp only [map_zsmul, chainMap_simplex]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact heqr (boundaryFace i x)

/-- In the second cover member the same intersection cycle occurs with the negative
sign.  Inclusion is injective on chains, so the cancellation can be checked in the
whole boundary using the differential of its cycle. -/
theorem otherFaces_boundary (hU : ∀ x, boundaryFace (0 : Fin (k+3)) x ∈ U)
    (hV : ∀ (i : Fin (k+2)) x, boundaryFace i.succ x ∈ V) :
    -((chainMap (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))).f k
        ((chainMap eqr).f k (boundaryChain k))) =
      (chains V).d (k+1) k (otherFaces hV) := by
  let jU := chainMap (ContinuousMap.subtypeVal U)
  let jV := chainMap (ContinuousMap.subtypeVal V)
  let a := simplexChain (firstFace hU)
  let b := otherFaces hV
  have hsum : (chains (Boundary (k+2))).d (k+1) k
      (jU.f (k+1) a + jV.f (k+1) b) = 0 := by
    rw [boundary_decomposition hU hV, d_boundaryChain]
  have hc := firstFace_boundary eqr heqr hU
  apply chainMap_injective (ContinuousMap.subtypeVal V) Subtype.val_injective k
  rw [map_neg, chainMap_comp_apply]
  rw [map_add] at hsum
  have hsum' := (congrArg₂ (· + ·) (jU.comm_apply (k+1) k a)
    (jV.comm_apply (k+1) k b)).symm.trans hsum
  change -((chainMap ((ContinuousMap.subtypeVal U).comp
    (ContinuousMap.inclusion (Set.inter_subset_left (s:=U) (t:=V))))).f k
    ((chainMap eqr).f k (boundaryChain k))) = _
  rw [← chainMap_comp_apply]
  change -(jU.f k ((chainMap (ContinuousMap.inclusion (Set.inter_subset_left (s:=U) (t:=V)))).f k
    ((chainMap eqr).f k (boundaryChain k)))) = jV.f k ((chains V).d (k+1) k b)
  rw [hc]
  exact (neg_eq_of_add_eq_zero_right hsum')

end IndependentOrientation
