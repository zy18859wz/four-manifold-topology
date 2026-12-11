import SurfaceConcordance.GeometricCircles

/-! Lemma 2.3 on all ordered pairs with nonidentity spatial label.
This includes the labels not fixed by inversion. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Topology FamilyParity
open scoped Manifold ContDiff

theorem finite_circles (B : Type*) [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [ChartedSpace ℝ B] :
    Finite (ConnectedComponents B) ∧ Nonempty ((Σ _ : ConnectedComponents B, Round) ≃ₜ B) := by
  letI := ChartedSpace.locallyConnectedSpace ℝ B
  have hc (k : ConnectedComponents B) : Nonempty (Round ≃ₜ {x : B // ConnectedComponents.mk x = k}) := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe k
    change Nonempty (Round ≃ₜ ↥((ConnectedComponents.mk (α := B)) ⁻¹' {ConnectedComponents.mk x}))
    rw [connectedComponents_preimage_singleton]
    letI := isCompact_iff_compactSpace.mp (isClosed_connectedComponent (x := x)).isCompact
    letI := isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := x))
    letI := (open_charts (connectedComponent x) isOpen_connectedComponent).some
    exact ⟨(External.compact_curve_circle _).some.symm⟩
  let e : (Σ _ : ConnectedComponents B, Round) ≃ B :=
    (Equiv.sigmaCongrRight (fun k => (hc k).some.toEquiv)).trans
      (Equiv.sigmaFiberEquiv ConnectedComponents.mk)
  have ce : Continuous e := continuous_sigma_iff.mpr fun k =>
    continuous_subtype_val.comp (hc k).some.continuous
  exact ⟨inferInstance,⟨ce.homeoOfEquivCompactToT2⟩⟩

variable {M E X : Type*} [TopologicalSpace M] [TopologicalSpace E] [TopologicalSpace X]
    [PathConnectedSpace E] (p : C(E,X)) (v : E) (a : C(M,X × I))
    (L : C(M,E)) (hL : ∀ z, p (L z) = (a z).1)

def orderedNonidentity : Set (OrderedDouble a) :=
  {q | SpatialCount.mapLabel p v a L hL q ≠ label _ 1}

def differentToOrdered (z : SpatialCount.Different a L) : OrderedDouble a :=
  ⟨z.val,fun h => z.property.2 (congrArg L h),z.property.1⟩

theorem differentToOrdered_embedding : IsEmbedding (differentToOrdered a L) :=
  IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal

theorem differentToOrdered_range (hc : IsCoveringMap (p : E → X)) :
    Set.range (differentToOrdered a L) = orderedNonidentity p v a L hL := by
  ext q
  change _ ↔ ¬fiberPairLabel p v _ _ (SpatialCount.spatialEq p a L hL q) = label _ 1
  rw [fiberPairLabel_identity_iff p v hc]
  exact ⟨by rintro ⟨z,rfl⟩;exact z.property.2,fun ne => ⟨⟨q.val,q.property.2,ne⟩,rfl⟩⟩

def differentOrderedEquiv (hc : IsCoveringMap (p : E → X)) :
    SpatialCount.Different a L ≃ₜ orderedNonidentity p v a L hL :=
  (differentToOrdered_embedding a L).toHomeomorph.trans
    (Homeomorph.setCongr (differentToOrdered_range p v a L hL hc))

theorem compact_ordered_nonidentity [CompactSpace M] [T2Space X] (hc : IsCoveringMap (p : E → X)) :
    IsCompact (orderedNonidentity p v a L hL) := by
  letI := isCompact_iff_compactSpace.mp (SpatialCount.isClosed_different p a L hL hc).isCompact
  exact isCompact_iff_compactSpace.mpr (differentOrderedEquiv p v a L hL hc).compactSpace

/-- Lemma 2.3. The index type in the topological sum is the intrinsic set
of connected components of the specified nonidentity ordered locus. -/
theorem ordered_nonidentity_finite_circles {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [T2Space X] [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X] {f g : C(S,X)} (A : Track f g)
    (L₀ : C(S × I,E)) (lift : ∀ z, p (L₀ z) = (A.map z).1)
    (hc : IsCoveringMap (p : E → X)) (fi : Function.Injective f) (gi : Function.Injective g)
    (reg : Generic A) :
    let U := orderedNonidentity p v A.map L₀ lift
    IsCompact U ∧ Finite (ConnectedComponents U) ∧
      Nonempty ((Σ _ : ConnectedComponents U, Round) ≃ₜ U) := by
  letI := covered_hausdorff hc
  letI := (different_charts A L₀ fi gi reg).some
  let h := compact_ordered_nonidentity p v A.map L₀ lift hc
  letI := isCompact_iff_compactSpace.mp h
  letI : T2Space (OrderedDouble A.map) := inferInstanceAs (T2Space {z : (S × I) × (S × I) // _})
  letI : ChartedSpace ℝ (orderedNonidentity p v A.map L₀ lift) :=
    (differentOrderedEquiv p v A.map L₀ lift hc).chartedSpace
  exact ⟨h,finite_circles _⟩
end SurfaceConcordance.Geometric
