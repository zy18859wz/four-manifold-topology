import SurfaceConcordance.FamilyLocusCharts

/-! The two endpoint spaces form the whole prescribed boundary of the
D-locus. For every subset of an endpoint, not only the whole endpoint,
the ordering cover agrees with the restriction of the family cover. -/
noncomputable section
namespace SurfaceConcordance.FamilyLocus
open Topology

variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace E] [TopologicalSpace X]
    [PathConnectedSpace E] (p : C(E,X)) (v : E) (A : C(I × M,X × I)) (L : C(I × M,E))
    (hL : ∀ z, p (L z) = (A z).1)

abbrev endLabel (r : I) : OrderedDouble (slice A r) → Label (pointedSubgroup p v) :=
  SpatialCount.mapLabel p v (slice A r) (slice L r) (fun x => hL (r,x))

theorem endLabel_swap (r : I) (q : OrderedDouble (slice A r)) :
    endLabel p v A L hL r q.swap = reverseLabel _ (endLabel p v A L hL r q) :=
  fiberPairLabel_swap p v (SpatialCount.spatialEq p (slice A r) (slice L r) (fun x => hL (r,x)) q)

theorem familyLabel_orderedIncl (r : I) (q : OrderedDouble (slice A r)) :
    familyLabel p v A L hL (orderedIncl A r q) = endLabel p v A L hL r q := rfl

variable (D : Coordinate (pointedSubgroup p v)) (r : I)
theorem end_locus_iff (u : UnorderedDouble (slice A r)) :
    unorderedIncl A r u ∈ locus (familyLabel p v A L hL) D ↔ u ∈ locus (endLabel p v A L hL r) D := by
  obtain ⟨q,rfl⟩ := Quotient.exists_rep u
  exact (mem_locus_iff _ D (familyLabel_swap p v A L hL) (orderedIncl A r q)).trans
    (mem_locus_iff _ D (endLabel_swap p v A L hL r) q).symm

def endIncl (u : locus (endLabel p v A L hL r) D) : locus (familyLabel p v A L hL) D :=
  ⟨unorderedIncl A r u.val,(end_locus_iff p v A L hL D r u.val).mpr u.property⟩

@[simp] theorem parameter_endIncl (u : locus (endLabel p v A L hL r) D) :
    parameter A (endIncl p v A L hL D r u).val = r := parameter_incl A r u.val

theorem endIncl_range :
    Set.range (endIncl p v A L hL D r) = {u | parameter A u.val = r} := by
  ext u
  constructor
  · rintro ⟨w,rfl⟩
    exact parameter_endIncl p v A L hL D r w
  · intro hx
    have hh : u.val ∈ Set.range (unorderedIncl A r) := by rw [unorderedIncl_range]; exact hx
    obtain ⟨z,hz⟩ := hh
    have hm : z ∈ locus (endLabel p v A L hL r) D :=
      (end_locus_iff p v A L hL D r z).mp (by rw [hz]; exact u.property)
    exact ⟨⟨z,hm⟩,Subtype.ext hz⟩

theorem endIncl_injective : Function.Injective (endIncl p v A L hL D r) :=
  fun _ _ h => Subtype.ext (unorderedIncl_injective A r (congrArg Subtype.val h))

theorem endIncl_embedding [T2Space M] : IsEmbedding (endIncl p v A L hL D r) :=
  IsEmbedding.subtypeVal.of_comp_iff.mp ((unorderedIncl_embedding A r).comp IsEmbedding.subtypeVal)

theorem endIncl_closed [T2Space M] : IsClosedEmbedding (endIncl p v A L hL D r) where
  toIsEmbedding := endIncl_embedding p v A L hL D r
  isClosed_range := by
    rw [endIncl_range]
    exact isClosed_eq ((parameter_continuous A).comp continuous_subtype_val) continuous_const

theorem ends_disjoint :
    Disjoint (Set.range (endIncl p v A L hL D 0)) (Set.range (endIncl p v A L hL D 1)) := by
  rw [endIncl_range,endIncl_range]
  exact Set.disjoint_left.mpr fun _ h k => zero_ne_one ((Eq.symm h).trans k)

theorem ends_exhaust :
    familyBoundary p v A L hL D =
      (Set.range (endIncl p v A L hL D 0)) ∪ (Set.range (endIncl p v A L hL D 1)) := by
  rw [endIncl_range,endIncl_range]
  rfl

/-- Both labelled endpoints with the topological coproduct topology. -/
def boundaryHomeo [T2Space M] :
    (locus (endLabel p v A L hL 0) D ⊕ locus (endLabel p v A L hL 1) D) ≃ₜ
    familyBoundary p v A L hL D := by
  let f := endIncl p v A L hL D 0
  let g := endIncl p v A L hL D 1
  have hd := Set.disjoint_left.mp (ends_disjoint p v A L hL D)
  have hi : Function.Injective (Sum.elim f g) := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (endIncl_injective p v A L hL D 0 h)
    · exact (hd (Set.mem_range_self x) ⟨y,h.symm⟩).elim
    · exact (hd (Set.mem_range_self y) ⟨x,h⟩).elim
    · exact congrArg Sum.inr (endIncl_injective p v A L hL D 1 h)
  have hr : Set.range (Sum.elim f g) = familyBoundary p v A L hL D := by
    rw [ends_exhaust]
    ext u
    constructor
    · rintro ⟨x|x,rfl⟩
      · exact Or.inl ⟨x,rfl⟩
      · exact Or.inr ⟨x,rfl⟩
    · rintro (⟨x,rfl⟩ | ⟨y,rfl⟩)
      · exact ⟨Sum.inl x,rfl⟩
      · exact ⟨Sum.inr y,rfl⟩
  have he := (endIncl_closed p v A L hL D 0).sumElim (endIncl_closed p v A L hL D 1) hi
  exact he.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)

def endOrderedIncl (u : (forgetOrder ⁻¹' locus (endLabel p v A L hL r) D)) :
    (forgetOrder ⁻¹' locus (familyLabel p v A L hL) D) :=
  ⟨orderedIncl A r u.val,(end_locus_iff p v A L hL D r (forgetOrder u.val)).mpr u.property⟩

theorem endOrderedIncl_embedding : IsEmbedding (endOrderedIncl p v A L hL D r) :=
  IsEmbedding.subtypeVal.of_comp_iff.mp ((orderedIncl_embedding A r).comp IsEmbedding.subtypeVal)

theorem restricted_endOrderedIncl (u : (forgetOrder ⁻¹' locus (endLabel p v A L hL r) D)) :
    restricted (familyLabel p v A L hL) D (endOrderedIncl p v A L hL D r u) =
    endIncl p v A L hL D r (restricted (endLabel p v A L hL r) D u) := rfl

variable (S : Set (locus (endLabel p v A L hL r) D))

theorem ordered_image_preimage :
    endOrderedIncl p v A L hL D r '' (restricted (endLabel p v A L hL r) D ⁻¹' S) =
    restricted (familyLabel p v A L hL) D ⁻¹' (endIncl p v A L hL D r '' S) := by
  ext q
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨_,hw,rfl⟩
  · rintro ⟨u,hu,h⟩
    have hm : q.val ∈ forgetOrder ⁻¹' (unorderedIncl A r '' {u.val}) :=
      ⟨u.val,rfl,congrArg Subtype.val h⟩
    rw [← orderedIncl_over_image A r] at hm
    obtain ⟨w,hw,hw'⟩ := hm
    have hw₀ : forgetOrder w = u.val := hw
    let w' : (forgetOrder ⁻¹' locus (endLabel p v A L hL r) D) :=
      ⟨w, by change forgetOrder w ∈ locus (endLabel p v A L hL r) D; rw [hw₀]; exact u.property⟩
    have hw₁ : restricted (endLabel p v A L hL r) D w' = u := Subtype.ext hw₀
    refine ⟨w',?_,Subtype.ext hw'⟩
    change restricted (endLabel p v A L hL r) D w' ∈ S
    rwa [hw₁]

def orderOverEnd :
    (restricted (endLabel p v A L hL r) D ⁻¹' S) ≃ₜ
    (restricted (familyLabel p v A L hL) D ⁻¹' (endIncl p v A L hL D r '' S)) :=
  ((endOrderedIncl_embedding p v A L hL D r).homeomorphImage _).trans
    (Homeomorph.setCongr (ordered_image_preimage p v A L hL D r S))

theorem orderOverEnd_commutes (q : (restricted (endLabel p v A L hL r) D ⁻¹' S)) :
    restricted (familyLabel p v A L hL) D (orderOverEnd p v A L hL D r S q).val =
    endIncl p v A L hL D r (restricted (endLabel p v A L hL r) D q.val) := rfl

end SurfaceConcordance.FamilyLocus
