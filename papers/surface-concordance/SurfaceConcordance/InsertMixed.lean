import SurfaceConcordance.InsertInclusion
import SurfaceConcordance.InsertMu

/-! A partition of the nonidentity pairs into a fixed domain and the mixed
region. No mixed pair can occur in a connected ordering cover. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open CircleCount SpatialCount Topology Set
variable {D T Y : Type*} [TopologicalSpace D] [TopologicalSpace T]
    {A : T → Y} {B : D → Y}

def pieces (U K : Set D) : Set (D × D) :=
  (interior K ×ˢ interior K) ∪ ((U ×ˢ (closure U)ᶜ) ∪ ((closure U)ᶜ ×ˢ U))

theorem pieces_open {U : Set D} (h : IsOpen U) (K : Set D) : IsOpen (pieces U K) :=
  (isOpen_interior.prod isOpen_interior).union
    ((h.prod isClosed_closure.isOpen_compl).union (isClosed_closure.isOpen_compl.prod h))

theorem not_mixed {U K : Set D} (op : IsOpen U) (sub : K ⊆ U)
    (k : ConnectedComponents (UnorderedDouble B)) (conn : IsConnected (orderedOver k))
    (piecesOnly : ∀ z ∈ orderedOver k, z.val ∈ pieces U K) {z : OrderedDouble B}
    (hz : z ∈ orderedOver k) : z.val.1 ∈ interior K ∧ z.val.2 ∈ interior K := by
  let a : OrderedDouble B → D := fun z => z.val.1
  have ca : Continuous a := continuous_fst.comp continuous_subtype_val
  have sides (w : OrderedDouble B) (hw : w ∈ orderedOver k) :
      w ∈ (a ⁻¹' U) ∪ (a ⁻¹' (closure U)ᶜ) := by
    rcases piecesOnly w hw with h|h|h
    · exact Or.inl (sub (interior_subset h.1))
    · exact Or.inl h.1
    · exact Or.inr h.1
  have contra (p q : OrderedDouble B) (hp : p ∈ orderedOver k) (hq : q ∈ orderedOver k)
      (u : p.val.1 ∈ U) (v : q.val.1 ∉ closure U) : False := by
    obtain ⟨w,_,hu,hv⟩ := conn.isPreconnected (a ⁻¹' U) (a ⁻¹' (closure U)ᶜ)
      (op.preimage ca) (isClosed_closure.isOpen_compl.preimage ca) (fun _ h => sides _ h)
      ⟨p,hp,u⟩ ⟨q,hq,v⟩
    exact hv (subset_closure hu)
  rcases piecesOnly z hz with h|h|h
  · exact h
  · exact (contra z z.swap hz (swap_mem_orderedOver hz) h.1 h.2).elim
  · exact (contra z.swap z (swap_mem_orderedOver hz) hz h.2 h.1).elim

variable (j : OpenPartialHomeomorph D T) (K : Set D)
structure Patch (A : T → Y) (B : D → Y) (j : OpenPartialHomeomorph D T) (K : Set D) : Prop where
  closed : IsClosed K
  inside : K ⊆ j.source
  extension : ∃ f : C(D,T), Set.EqOn f j j.source
  agrees : ∀ u ∈ K, B u = A (j u)
  contains : ∀ z : OrderedDouble A, z.val.1 ∈ j.target ∧ j.symm z.val.1 ∈ interior K

namespace Patch
variable {j K} (h : Patch A B j K)

include h in
theorem projected (z : OrderedDouble A) : B (j.symm z.val.1) = A z.val.1 := by
  rw [h.agrees _ (interior_subset (h.contains z).2),j.right_inv (h.contains z).1]

def pair (z : OrderedDouble A) : OrderedDouble B :=
  ⟨(j.symm z.val.1,j.symm z.val.2), fun e => z.property.1
    (j.symm.injOn (h.contains z).1 (h.contains z.swap).1 e),
    (h.projected z).trans (z.property.2.trans (h.projected z.swap).symm)⟩

theorem pair_mem (z : OrderedDouble A) : (h.pair z).val ∈ interior K ×ˢ interior K :=
  ⟨(h.contains z).2,(h.contains z.swap).2⟩

theorem pair_range (z : OrderedDouble B) (hz : z.val ∈ K ×ˢ K) : z ∈ range h.pair := by
  have h₁ := h.inside hz.1
  have h₂ := h.inside hz.2
  let t : OrderedDouble A := ⟨(j z.val.1,j z.val.2),fun e => z.property.1 (j.injOn h₁ h₂ e),
    (h.agrees _ hz.1).symm.trans (z.property.2.trans (h.agrees _ hz.2))⟩
  exact ⟨t,Subtype.ext (Prod.ext (j.left_inv h₁) (j.left_inv h₂))⟩

theorem clopen : IsClopen (range h.pair) := by
  constructor
  · have e : range h.pair = Subtype.val ⁻¹' (K ×ˢ K) := by
      ext z
      exact ⟨by rintro ⟨v,rfl⟩; exact ⟨interior_subset (h.pair_mem v).1,
        interior_subset (h.pair_mem v).2⟩, h.pair_range z⟩
    rw [e]
    exact (h.closed.prod h.closed).preimage continuous_subtype_val
  · have e : range h.pair = Subtype.val ⁻¹' (interior K ×ˢ interior K) := by
      ext z
      exact ⟨by rintro ⟨v,rfl⟩; exact h.pair_mem v,
        fun m => h.pair_range z ⟨interior_subset m.1,interior_subset m.2⟩⟩
    rw [e]
    exact (isOpen_interior.prod isOpen_interior).preimage continuous_subtype_val

theorem embedding : IsEmbedding h.pair := by
  let f : OrderedDouble A → T × T := Subtype.val
  let g : OrderedDouble B → D × D := Subtype.val
  have c : Continuous h.pair := by
    apply Continuous.subtype_mk
    exact ((j.symm.continuousOn.comp_continuous (continuous_fst.comp continuous_subtype_val)
      (fun z => (h.contains z).1))).prodMk
      (j.symm.continuousOn.comp_continuous (continuous_snd.comp continuous_subtype_val)
        (fun (z : OrderedDouble A) => (h.contains z.swap).1))
  obtain ⟨u,hu⟩ := h.extension
  let k : OrderedDouble B → T × T := fun z => (u z.val.1,u z.val.2)
  have hc : Continuous k :=
    (u.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (u.continuous.comp (continuous_snd.comp continuous_subtype_val))
  apply IsEmbedding.of_comp c hc
  have eq : k ∘ h.pair = f := by
    ext z
    · exact (hu (h.inside (interior_subset (h.pair_mem z).1))).trans (j.right_inv (h.contains z).1)
    · exact (hu (h.inside (interior_subset (h.pair_mem z).2))).trans (j.right_inv (h.contains z.swap).1)
  rw [eq]
  exact IsEmbedding.subtypeVal

def inclusion : Inclusion A B where
  pair := h.pair
  embedding := h.embedding
  clopen := h.clopen
  swap _ := rfl
end Patch
end SurfaceConcordance.Sphere

