import SurfaceConcordance.ConcatAdditivity

/-! Local connectedness of the distinct-lift locus is inherited by concatenation.
Hence the two summands and the supplied cover suffice for the finite count. -/
noncomputable section
namespace SurfaceConcordance.Concat
open SpatialCount Topology Set
variable {P E X : Type*} [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace X]
  {A C : C(P,X × I)} {L R : C(P,E)}

def asPair (z : Different A L) : OrderedDouble A :=
  ⟨z.val,fun he => z.property.2 (congrArg L he), z.property.1⟩

theorem embedding_asPair : IsEmbedding (asPair (A := A) (L := L)) := by
  apply (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal (p := fun z : P × P =>
    z.1 ≠ z.2 ∧ A z.1 = A z.2))).mp
  exact IsEmbedding.subtypeVal

namespace Inclusion
variable (i : Inclusion A C)
  (pres : ∀ z : OrderedDouble A,
    L z.val.1 ≠ L z.val.2 ↔ R (i.pair z).val.1 ≠ R (i.pair z).val.2)

def onDifferent (pres : ∀ z : OrderedDouble A,
    L z.val.1 ≠ L z.val.2 ↔ R (i.pair z).val.1 ≠ R (i.pair z).val.2)
    (z : Different A L) : Different C R :=
  ⟨(i.pair (asPair z)).val,(i.pair (asPair z)).property.2,(pres _).mp z.property.2⟩

theorem different_mem (w : Different C R) :
    w ∈ range (i.onDifferent pres) ↔ asPair w ∈ range i.pair := by
  constructor
  · rintro ⟨z,rfl⟩; exact ⟨asPair z,rfl⟩
  · rintro ⟨z,hz⟩
    have hne : R (i.pair z).val.1 ≠ R (i.pair z).val.2 := by rw [hz]; exact w.property.2
    refine ⟨⟨z.val,z.property.2,(pres z).mpr hne⟩,Subtype.ext ?_⟩
    exact congrArg (fun q : OrderedDouble C => q.val) hz

theorem open_different : IsOpenEmbedding (i.onDifferent pres) := by
  constructor
  · apply (IsEmbedding.of_comp_iff (embedding_asPair (A := C) (L := R))).mp
    exact i.embedding.comp embedding_asPair
  · rw [show range (i.onDifferent pres) = asPair ⁻¹' range i.pair from Set.ext (i.different_mem pres)]
    exact i.clopen.isOpen.preimage embedding_asPair.continuous

end Inclusion

theorem connected_neighbourhood_of_open_embedding {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [LocallyConnectedSpace M]
    {f : M → N} (hf : IsOpenEmbedding f) {x : N} (hx : x ∈ range f)
    {U : Set N} (hU : U ∈ 𝓝 x) :
    ∃ V : Set N, V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨W,hw,ho,hz,hc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    (inferInstance : LocallyConnectedSpace M) z _ (hf.continuous.continuousAt.preimage_mem_nhds hU)
  exact ⟨f '' W,image_subset_iff.mpr hw,hf.isOpenMap _ ho,mem_image_of_mem _ hz,
    hc.image _ hf.continuous.continuousOn⟩

variable {S : Type*} [TopologicalSpace S] {F₀ F₁ F₂ : C(S,X)}
  (A : Track F₀ F₁) (B : Track F₁ F₂) (L R : C(S × I,E))
  (join : ∀ s, L (s,1) = R (s,0)) (hi : Function.Injective F₁)

include hi in
theorem locallyConnected_concat
    [LocallyConnectedSpace (Different A.map L)] [LocallyConnectedSpace (Different B.map R)] :
    LocallyConnectedSpace (Different (concat A B).map (paste L R join)) := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro x U hu
  by_cases hl : asPair x ∈ range (pairLow A B)
  · have ph : ∀ z : OrderedDouble A.map, L z.val.1 ≠ L z.val.2 ↔
        paste L R join ((left A B hi).pair z).val.1 ≠
          paste L R join ((left A B hi).pair z).val.2 := by
      intro z
      change _ ↔ paste L R join (timeMap low z.val.1) ≠ paste L R join (timeMap low z.val.2)
      rw [paste_low,paste_low]
    exact connected_neighbourhood_of_open_embedding ((left A B hi).open_different ph)
      (((left A B hi).different_mem ph x).mpr hl) hu
  · have hr : asPair x ∈ range (pairHigh A B) := by
      by_contra hn
      exact hl ((partition A B hi _).mpr hn)
    have ph : ∀ z : OrderedDouble B.map, R z.val.1 ≠ R z.val.2 ↔
        paste L R join ((right A B hi).pair z).val.1 ≠
          paste L R join ((right A B hi).pair z).val.2 := by
      intro z
      change _ ↔ paste L R join (timeMap high z.val.1) ≠ paste L R join (timeMap high z.val.2)
      rw [paste_high,paste_high]
    exact connected_neighbourhood_of_open_embedding ((right A B hi).open_different ph)
      (((right A B hi).different_mem ph x).mpr hr) hu

/-- Lemma 2.6(1) for the actual count on the two representatives. No regularity
or finiteness premise on their concatenation is needed. -/
theorem additivity [CompactSpace S] [T2Space S] [T2Space X] [PathConnectedSpace E]
    (p : C(E,X)) (v : E) (hc : IsCoveringMap (p : E → X))
    (hL : ∀ z, p (L z) = (A.map z).1) (hR : ∀ z, p (R z) = (B.map z).1)
    [LocallyConnectedSpace (Different A.map L)] [LocallyConnectedSpace (Different B.map R)] :
    letI := locallyConnected_concat A B L R join hi
    trackVector p v (concat A B) (paste L R join) (pasted_lift A B p L R hL hR join) hc =
      trackVector p v A L hL hc + trackVector p v B R hR hc := by
  let _ := locallyConnected_concat A B L R join hi
  exact trackVector_concat A B p L R hL hR join v hi hc

end SurfaceConcordance.Concat
