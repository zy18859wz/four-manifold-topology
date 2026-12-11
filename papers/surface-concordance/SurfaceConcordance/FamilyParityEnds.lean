import SurfaceConcordance.FamilyParityCount
import SurfaceConcordance.FamilyLocusSpatial

/-! The parametrized boundary of a family is made from the actual unordered
components of its endpoint maps. The connected restrictions of the family
ordering cover recover exactly the endpoint components in the parity count. -/
noncomputable section
namespace SurfaceConcordance.FamilyParity
open CircleCount FamilyLocus Topology
open scoped Classical

private theorem stripRestriction {B E T : Type*} (p : E → B) (S : Set B) (c : T → S) :
    Subtype.val '' (S.restrictPreimage p ⁻¹' Set.range c) =
    p ⁻¹' Set.range (Subtype.val ∘ c) := by
  ext z
  constructor
  · rintro ⟨q,⟨x,hx⟩,rfl⟩
    exact ⟨x,congrArg Subtype.val hx⟩
  · rintro ⟨x,hx⟩
    have hz : p z ∈ S := hx ▸ (c x).property
    exact ⟨⟨z,hz⟩,⟨x,Subtype.ext hx⟩,rfl⟩

universe u
variable {M : Type u} {Y G : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [Group G] {H : Subgroup G} (A : C(I × M,Y))
    (d : OrderedDouble (total A) → Label H) (D : Coordinate H) (r : I)

/-- Restrict both the coincidence and its actual label to one time fiber. -/
def sliceLabel : OrderedDouble (slice A r) → Label H := d ∘ orderedIncl A r

theorem incl_label (u : UnorderedDouble (slice A r))
    (hu : u ∈ locus (sliceLabel A d r) D) : unorderedIncl A r u ∈ locus d D := by
  obtain ⟨q,rfl,hq⟩ := hu
  exact ⟨orderedIncl A r q,rfl,hq⟩

theorem incl_label_iff (sw : ∀ q, d q.swap = reverseLabel H (d q))
    (u : UnorderedDouble (slice A r)) :
    unorderedIncl A r u ∈ locus d D ↔ u ∈ locus (sliceLabel A d r) D := by
  obtain ⟨q,rfl⟩ := Quotient.exists_rep u
  exact (mem_locus_iff d D sw (orderedIncl A r q)).trans
    (mem_locus_iff (sliceLabel A d r) D (fun z => sw (orderedIncl A r z)) q).symm

abbrev CirclesOn (d : OrderedDouble (total A) → Label H) (D : Coordinate H) (r : I) :=
  ∀ k : LabelComponents (sliceLabel A d r) D, Nonempty (componentSet k.val ≃ₜ Round)

variable (cr : CirclesOn A d D r)

def boundaryCurve (k : LabelComponents (sliceLabel A d r) D) : C(Round,locus d D) :=
  ⟨fun x => ⟨unorderedIncl A r (trace _ D cr k x),
      incl_label A d D r _ (labelled_subset _ D k ((cr k).some.symm x).property)⟩,
    ((unorderedIncl_continuous A r).comp (trace _ D cr k).continuous).subtype_mk _⟩

theorem parameter_curve (k : LabelComponents (sliceLabel A d r) D) (x : Round) :
    parameter A (boundaryCurve A d D r cr k x).val = r :=
  parameter_incl A r _

theorem curve_injective : Function.Injective
    (fun z : LabelComponents (sliceLabel A d r) D × Round => boundaryCurve A d D r cr z.1 z.2) :=
  fun _ _ h => trace_injective _ D cr (unorderedIncl_injective A r (congrArg Subtype.val h))

theorem curve_exhaustive (sw : ∀ q, d q.swap = reverseLabel H (d q)) (lc : IsLocallyConstant d)
    (u : locus d D) (hu : parameter A u.val = r) : ∃ k x, boundaryCurve A d D r cr k x = u := by
  obtain ⟨w,hw⟩ := show u.val ∈ Set.range (unorderedIncl A r) by rw [unorderedIncl_range]; exact hu
  have he : w ∈ locus (sliceLabel A d r) D :=
    (incl_label_iff A d D r sw w).mp (hw.symm ▸ u.property)
  have cs : IsLocallyConstant (sliceLabel A d r) := lc.comp_continuous (orderedIncl_continuous A r)
  obtain ⟨k,hk⟩ := covers_locus _ D (fun q => sw (orderedIncl A r q)) cs ⟨w,he⟩
  obtain ⟨x,hx⟩ := show w ∈ Set.range (trace _ D cr k) by rw [trace_range]; exact hk
  exact ⟨k,x,Subtype.ext ((congrArg (unorderedIncl A r) hx).trans hw)⟩

/-- The homeomorphism is between the full ordered inverse images. -/
def restrictionHomeomorph (k : LabelComponents (sliceLabel A d r) D) :
    (restricted d D ⁻¹' Set.range (boundaryCurve A d D r cr k)) ≃ₜ orderedOver k.val := by
  let S := componentSet k.val
  let T := restricted d D ⁻¹' Set.range (boundaryCurve A d D r cr k)
  have e : Subtype.val '' T = forgetOrder ⁻¹' (unorderedIncl A r '' S) := by
    have eq : Subtype.val ∘ ⇑(boundaryCurve A d D r cr k) = unorderedIncl A r ∘ ⇑(trace _ D cr k) := rfl
    exact (stripRestriction forgetOrder (locus d D) (boundaryCurve A d D r cr k)).trans (by
      rw [eq,Set.range_comp,trace_range])
  exact ((IsEmbedding.subtypeVal.homeomorphImage T).trans (Homeomorph.setCongr e)).trans
    (orderedOverImage A r S).symm

theorem restriction_connected (k : LabelComponents (sliceLabel A d r) D) :
    IsConnected (restricted d D ⁻¹' Set.range (boundaryCurve A d D r cr k)) ↔
    IsConnected (orderedOver k.val) := by
  rw [isConnected_iff_connectedSpace,isConnected_iff_connectedSpace]
  exact (restrictionHomeomorph A d D r cr k).connectedSpace_iff

theorem sum_restriction [Finite (Crossed (slice A r) H (sliceLabel A d r))]
    [Fintype (LabelComponents (sliceLabel A d r) D)] :
    (∑ k, if IsConnected (restricted d D ⁻¹' Set.range (boundaryCurve A d D r cr k))
      then (1:ZMod 2) else 0) = genericVector (sliceLabel A d r) D := by
  rw [coordinate_as_sum _ D cr]
  simp only [restriction_connected]

end SurfaceConcordance.FamilyParity
