import SurfaceConcordance.FamilyLocusEnds

/-! The parameterized nonidentity locus inside the full compact product,
and its identification with the actual ordered double locus with its
spatial-cover labels. No assumption on genericity is used here. -/
noncomputable section
namespace SurfaceConcordance.FamilyLocus
open Topology

instance unorderedT2 {M Y : Type*} [TopologicalSpace M] [T2Space M] (f : M → Y) :
    T2Space (UnorderedDouble f) := by
  letI : T2Space (OrderedDouble f) := inferInstanceAs (T2Space {z : M × M // _})
  have h : IsOpenQuotientMap (forgetOrder (A := f)) :=
    ⟨Quotient.mk_surjective,quotient_forgetOrder.continuous,
      OrderedDouble.isCoveringMap_forgetOrder.isOpenMap⟩
  apply (t2Space_iff_of_isOpenQuotientMap h).mpr
  have heq : {z : OrderedDouble f × OrderedDouble f | forgetOrder z.1 = forgetOrder z.2} =
      {z | z.1 = z.2} ∪ {z | z.1.swap = z.2} := Set.ext fun z => forgetOrder_eq_iff _ _
  rw [heq]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq (OrderedDouble.continuous_swap.comp continuous_fst) continuous_snd)

variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace E] [TopologicalSpace X]
    (p : C(E,X)) (v : E) (A : C(I × M,X × I)) (L : C(I × M,E))
    (hL : ∀ z, p (L z) = (A z).1)

/-- A closed subset of the full product. Its equalities refer to the target
clock and the spatial image simultaneously. -/
def different : Set (I × (M × M)) :=
  {z | A (z.1,z.2.1) = A (z.1,z.2.2) ∧ L (z.1,z.2.1) ≠ L (z.1,z.2.2)}

include hL in
theorem different_closed [T2Space X] (hc : IsCoveringMap (p : E → X)) :
    IsClosed (different A L) := by
  let z : I × (M × M) → ((I × M) × (I × M)) := fun x => ((x.1,x.2.1),(x.1,x.2.2))
  have hz : Continuous z := (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact (SpatialCount.isClosed_different p A L hL hc).preimage hz

include hL in
theorem different_compact [CompactSpace M] [T2Space X] (hc : IsCoveringMap (p : E → X)) :
    IsCompact (different A L) := (different_closed p A L hL hc).isCompact

def orderDifferent (z : different A L) : OrderedDouble (total A) :=
  ⟨((z.val.1,z.val.2.1),(z.val.1,z.val.2.2)),fun h => z.property.2 (congrArg L h),
    Prod.ext z.property.1 rfl⟩

theorem continuous_orderDifferent : Continuous (orderDifferent A L) := by
  have c : Continuous (fun z : different A L => z.val) := continuous_subtype_val
  exact ((c.fst.prodMk c.snd.fst).prodMk (c.fst.prodMk c.snd.snd)).subtype_mk _

theorem embedding_orderDifferent : IsEmbedding (orderDifferent A L) := by
  let b : OrderedDouble (total A) → I × M × M :=
    fun q => (q.val.1.1, q.val.1.2, q.val.2.2)
  have c : Continuous (fun q : OrderedDouble (total A) => q.val) := continuous_subtype_val
  have cb : Continuous b := c.fst.fst.prodMk (c.fst.snd.prodMk c.snd.snd)
  exact IsEmbedding.of_comp (continuous_orderDifferent A L) cb IsEmbedding.subtypeVal

include hL in
theorem spatialEq (q : OrderedDouble (total A)) : p (L q.val.1) = p (L q.val.2) :=
  (hL _).trans ((congrArg (fun z : (X × I) × I => z.1.1) q.property.2).trans (hL _).symm)

variable [PathConnectedSpace E]
def familyLabel (q : OrderedDouble (total A)) : Label (pointedSubgroup p v) :=
  fiberPairLabel p v (L q.val.1) (L q.val.2) (spatialEq p A L hL q)

theorem familyLabel_swap (q : OrderedDouble (total A)) :
    familyLabel p v A L hL q.swap = reverseLabel _ (familyLabel p v A L hL q) :=
  fiberPairLabel_swap p v (spatialEq p A L hL q)

theorem familyLabel_lc [LocallyPathConnectedSpace X] (hc : IsCoveringMap (p : E → X)) :
    IsLocallyConstant (familyLabel p v A L hL) :=
  fiberPairLabel_locallyConstant_of_localHomeomorph p v hc.isLocalHomeomorph
    ⟨_, L.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩
    ⟨_, L.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩ _

theorem different_range (hc : IsCoveringMap (p : E → X)) :
    Set.range (orderDifferent A L) =
    {q | familyLabel p v A L hL q ≠ label _ 1} := by
  ext q
  change _ ↔ ¬fiberPairLabel p v _ _ (spatialEq p A L hL q) = label _ 1
  rw [fiberPairLabel_identity_iff p v hc]
  constructor
  · rintro ⟨x,rfl⟩
    exact x.property.2
  · intro h
    have hb : (q.val.1.1,q.val.2.2) = q.val.2 := Prod.ext (synchronized A q) rfl
    refine ⟨⟨(q.val.1.1,q.val.1.2,q.val.2.2),?_⟩, Subtype.ext (Prod.ext rfl hb)⟩
    change A q.val.1 = A (q.val.1.1,q.val.2.2) ∧ L q.val.1 ≠ L (q.val.1.1,q.val.2.2)
    rw [hb]
    exact ⟨congrArg Prod.fst q.property.2,h⟩

/-- The parameter-space model and the ordered nonidentity family have
identical topology and coincide on both parameter faces. -/
def differentHomeo (hc : IsCoveringMap (p : E → X)) :
    different A L ≃ₜ {q | familyLabel p v A L hL q ≠ label _ 1} :=
  (embedding_orderDifferent A L).toHomeomorph.trans
    (Homeomorph.setCongr (different_range p v A L hL hc))

theorem compact_nonidentity [CompactSpace M] [T2Space X] (hc : IsCoveringMap (p : E → X)) :
    IsCompact {q | familyLabel p v A L hL q ≠ label _ 1} := by
  rw [← different_range p v A L hL hc]
  letI := isCompact_iff_compactSpace.mp (different_compact p A L hL hc)
  exact isCompact_range (continuous_orderDifferent A L)

variable (D : Coordinate (pointedSubgroup p v))
def selected : Set (different A L) :=
  {z | familyLabel p v A L hL (orderDifferent A L z) = D.val}

theorem selected_clopen [LocallyPathConnectedSpace X] (hc : IsCoveringMap (p : E → X)) :
    IsClopen (selected p v A L hL D) :=
  ((familyLabel_lc p v A L hL hc).isClopen_fiber D.val).preimage
    (continuous_orderDifferent A L)

def orderedSelected (hc : IsCoveringMap (p : E → X)) :
    selected p v A L hL D ≃ₜ (forgetOrder ⁻¹' locus (familyLabel p v A L hL) D) := by
  let h := differentHomeo p v A L hL hc
  let l := familyLabel p v A L hL
  let U : Set (OrderedDouble (total A)) := forgetOrder ⁻¹' locus l D
  have hu (q : U) : l q.val ≠ label _ 1 :=
    fun e => D.property.2 (((mem_locus_iff l D (familyLabel_swap p v A L hL) _).mp q.property).symm.trans e)
  let e : U → {q | l q ≠ label _ 1} := fun q => ⟨q.val,hu q⟩
  have ce : Continuous e := continuous_subtype_val.subtype_mk _
  let j : selected p v A L hL D → U := fun z =>
    ⟨orderDifferent A L z.val,(mem_locus_iff l D (familyLabel_swap p v A L hL) _).mpr z.property⟩
  have left (z : selected p v A L hL D) : h.symm (e (j z)) = z.val := h.symm_apply_apply z.val
  have right (q : U) : orderDifferent A L (h.symm (e q)) = q.val :=
    congrArg Subtype.val (h.apply_symm_apply (e q))
  have mem (q : U) : h.symm (e q) ∈ selected p v A L hL D := by
    change l (orderDifferent A L (h.symm (e q))) = D.val
    rw [right]
    exact (mem_locus_iff l D (familyLabel_swap p v A L hL) _).mp q.property
  exact ⟨⟨j,fun q => ⟨_,mem q⟩,fun z => Subtype.ext (left z),fun q => Subtype.ext (right q)⟩,
    ((continuous_orderDifferent A L).comp continuous_subtype_val).subtype_mk _,
    (h.symm.continuous.comp ce).subtype_mk _⟩

theorem compact_family_locus [CompactSpace M] [T2Space X] [LocallyPathConnectedSpace X]
    (hc : IsCoveringMap (p : E → X)) :
    CompactSpace (locus (familyLabel p v A L hL) D) := by
  let l := familyLabel p v A L hL
  letI := isCompact_iff_compactSpace.mp (different_compact p A L hL hc)
  letI := isCompact_iff_compactSpace.mp (selected_clopen p v A L hL D hc).isClosed.isCompact
  letI := (orderedSelected p v A L hL D hc).compactSpace
  exact (surjective_restricted l D).compactSpace
    ((quotient_forgetOrder.continuous.comp continuous_subtype_val).subtype_mk _)

end SurfaceConcordance.FamilyLocus
