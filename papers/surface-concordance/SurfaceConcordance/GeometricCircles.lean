import SurfaceConcordance.GenericTracks
import SurfaceConcordance.FamilyParityCount
import SurfaceConcordance.FamilyLocusSpatial

/-! For a transverse track the compact nonidentity components of the
actual unordered quotient are circles. Neither the identity locus nor the
entire deleted square is assumed compact. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Topology CircleCount FamilyParity
open scoped Manifold ContDiff

theorem open_charts {B : Type*} [TopologicalSpace B] [ChartedSpace ℝ B]
    (U : Set B) (ho : IsOpen U) : Nonempty (ChartedSpace ℝ U) := by
  have h : ∀ x : U, ∃ e : OpenPartialHomeomorph U ℝ, x ∈ e.source := by
    intro x
    obtain ⟨e,hx,he⟩ := ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph x
    exact ⟨e.trans (chartAt ℝ x.val),hx,by
      change e x ∈ (chartAt ℝ x.val).source
      rw [← he]
      exact mem_chart_source ℝ _⟩
  choose c hc using h
  exact ⟨⟨Set.range c,c,hc,fun x => ⟨x,rfl⟩⟩⟩

theorem component_eq {N Y : Type*} [TopologicalSpace N] {a : N → Y}
    (u : UnorderedDouble a) :
    componentSet (ConnectedComponents.mk u) = connectedComponent u :=
  connectedComponents_preimage_singleton

theorem component_circle_of_compact {N Y : Type*} [TopologicalSpace N] [T2Space N]
    {a : N → Y} [ChartedSpace ℝ (UnorderedDouble a)]
    (k : ConnectedComponents (UnorderedDouble a)) (h : IsCompact (componentSet k)) :
    Nonempty (componentSet k ≃ₜ Round) := by
  obtain ⟨u,rfl⟩ := ConnectedComponents.surjective_coe k
  rw [component_eq] at h ⊢
  letI := ChartedSpace.locallyConnectedSpace ℝ (UnorderedDouble a)
  letI := isCompact_iff_compactSpace.mp h
  letI := isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := u))
  letI := (open_charts (connectedComponent u) isOpen_connectedComponent).some
  exact External.compact_curve_circle _

variable {M E X : Type*} [TopologicalSpace M] [TopologicalSpace E] [TopologicalSpace X]

/-- Compactness for each labelled component follows from closedness of
a full connected component and compactness of the distinct-lift locus. -/
theorem component_compact [CompactSpace M] [T2Space X] [PathConnectedSpace E]
    (p : C(E,X)) (v : E) (A : C(M,X × I)) (L : C(M,E)) (hL : ∀ z, p (L z) = (A z).1)
    (hc : IsCoveringMap (p : E → X)) (D : Coordinate (pointedSubgroup p v))
    (k : LabelComponents (SpatialCount.mapLabel p v A L hL) D) : IsCompact (componentSet k.val) := by
  letI := isCompact_iff_compactSpace.mp (SpatialCount.isClosed_different p A L hL hc).isCompact
  have hh := isCompact_range (SpatialCount.continuous_toUnordered A L)
  apply hh.of_isClosed_subset
  · have hclosed (l : ConnectedComponents (UnorderedDouble A)) : IsClosed (componentSet l) := by
      obtain ⟨u,rfl⟩ := ConnectedComponents.surjective_coe l
      rw [component_eq]
      exact isClosed_connectedComponent
    exact hclosed k.val
  · intro u hu
    obtain ⟨q,rfl⟩ := Quotient.exists_rep u
    have ne : L q.val.1 ≠ L q.val.2 := by
      intro e
      have hid := (fiberPairLabel_identity_iff p v hc (SpatialCount.spatialEq p A L hL q)).mpr e
      exact D.property.2 ((k.property q hu).symm.trans hid)
    exact ⟨⟨q.val,q.property.2,ne⟩,rfl⟩

variable {S : Type*} [TopologicalSpace S] {f g : C(S,X)} (A : Track f g)
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]

theorem different_lc [T2Space E] (L : C(S × I,E)) (fi : Function.Injective f)
    (gi : Function.Injective g) (reg : Generic A) :
    LocallyConnectedSpace (SpatialCount.Different A.map L) := by
  letI := (different_charts A L fi gi reg).some
  exact ChartedSpace.locallyConnectedSpace ℝ _

theorem unordered_charts [T2Space S] (fi : Function.Injective f)
    (gi : Function.Injective g) (reg : Generic A) : Nonempty (ChartedSpace ℝ (UnorderedDouble A.map)) := by
  letI := (ordered_charts A fi gi reg).some
  exact ⟨OrderedDouble.isCoveringMap_forgetOrder.isLocalHomeomorph.chartedSpace
    Quotient.mk_surjective⟩

theorem unordered_lc [T2Space S] (fi : Function.Injective f)
    (gi : Function.Injective g) (reg : Generic A) : LocallyConnectedSpace (UnorderedDouble A.map) := by
  letI := (unordered_charts A fi gi reg).some
  exact ChartedSpace.locallyConnectedSpace ℝ _

theorem component_circle [T2Space S] [CompactSpace S] [T2Space X] [PathConnectedSpace E]
    (p : C(E,X)) (v : E) (L : C(S × I,E)) (hL : ∀ z, p (L z) = (A.map z).1)
    (hc : IsCoveringMap (p : E → X)) (fi : Function.Injective f)
    (gi : Function.Injective g) (reg : Generic A) (D : Coordinate (pointedSubgroup p v))
    (k : LabelComponents (SpatialCount.mapLabel p v A.map L hL) D) :
    Nonempty (componentSet k.val ≃ₜ Round) := by
  letI := (unordered_charts A fi gi reg).some
  exact component_circle_of_compact k.val (component_compact p v A.map L hL hc D k)

end SurfaceConcordance.Geometric
