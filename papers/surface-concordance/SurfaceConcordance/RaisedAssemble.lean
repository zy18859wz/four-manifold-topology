import SurfaceConcordance.RaisedSum

/-! Group the finite set of actual raised points by the component of the
unordered double locus of the track below them. That whole locus need not
be compact and may have infinitely many components. -/
noncomputable section
namespace SurfaceConcordance.Raised
open Set Topology Geometric SignedTarget CircleCount
open scoped Manifold ContDiff Classical
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] [PathConnectedSpace E]
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X) (A : C(S × I,X × I))
    (h : C(S × I,ℝ)) (p : C(E,X)) (v : E) (L : C(S × I,E)) (hL : ∀ z, p (L z) = (A z).1)
    [T2Space S] [Finite (UnorderedDouble (map A h))]

/-- Reduction to the individual components with non-self-dual label
that meet the height-zero set. This is a finite partition even if the
entire double curve has infinitely many components. -/
theorem remainder_zero_of_components
    (lc : IsLocallyConstant (SpatialCount.mapLabel p v A L hL))
    (cancel : ∀ K : ConnectedComponents (UnorderedDouble A),
      (∃ u : UnorderedDouble (map A h), (unordered A h u).val ∈ componentSet K) →
      (∀ q ∈ orderedOver K, reverseLabel _ (SpatialCount.mapLabel p v A L hL q) ≠
        SpatialCount.mapLabel p v A L hL q) →
      ∀ [Fintype {u : UnorderedDouble (map A h) // (unordered A h u).val ∈ componentSet K}],
        (∑ u : {u : UnorderedDouble (map A h) // (unordered A h u).val ∈ componentSet K},
          signedPoint o w A h p v L hL u.val) = 0) :
    remainder o w A h p v L hL = 0 := by
  letI := Fintype.ofFinite (UnorderedDouble (map A h))
  let k := fun u => ConnectedComponents.mk (unordered A h u).val
  let ks := Finset.univ.image k
  let d := SpatialCount.mapLabel p v A L hL
  have sw (q : OrderedDouble A) : d q.swap = reverseLabel _ (d q) :=
    fiberPairLabel_swap p v (SpatialCount.spatialEq p A L hL q)
  unfold remainder
  rw [← Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=ks) (g:=k)
    (fun _ h => Finset.mem_image_of_mem _ h)]
  apply Finset.sum_eq_zero
  intro K hK
  have meet : ∃ u : UnorderedDouble (map A h), (unordered A h u).val ∈ componentSet K := by
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hK
    exact ⟨u,hu⟩
  by_cases mixed : ∀ q ∈ orderedOver K, reverseLabel _ (d q) ≠ d q
  · have no (u : UnorderedDouble (map A h)) (hu : k u = K) :
        ¬ selfDualAt A d (unordered A h u).val := by
      rintro ⟨q,e,he⟩
      exact mixed q (show forgetOrder q ∈ componentSet K by rw [e];exact hu) he
    calc
      _ = ∑ u ∈ Finset.univ.filter (fun u => k u = K), signedPoint o w A h p v L hL u := by
        apply Finset.sum_congr rfl
        intro u hu
        exact ite_eq_right (no _ (Finset.mem_filter.mp hu).2)
      _ = 0 := by
        rw [Finset.sum_subtype (p:=fun u => (unordered A h u).val ∈ componentSet K) _
          (fun u => by simp [k,componentSet])]
        exact cancel K meet mixed
  · push Not at mixed
    obtain ⟨q,hq,eq⟩ := mixed
    have sub : componentSet K ⊆ {u | selfDualAt A d u} := by
      have conn : IsPreconnected (componentSet K) := by
        obtain ⟨u,rfl⟩ := ConnectedComponents.surjective_coe K
        rw [component_eq]
        exact isPreconnected_connectedComponent
      exact conn.subset_isClopen (selfDualAt_clopen A d sw lc)
        ⟨forgetOrder q,hq,⟨q,rfl,eq⟩⟩
    exact Finset.sum_eq_zero (fun u hu => ite_eq_left (show selfDualAt A d (unordered A h u).val from
      sub (Finset.mem_filter.mp hu).2))
end SurfaceConcordance.Raised
