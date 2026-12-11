import SurfaceConcordance.CircleCount
import SurfaceConcordance.OrderingCover

/-! The restriction of a two-sheeted ordering cover to a clopen union of
components. All component spaces below are those of actual maps. -/
noncomputable section
namespace SurfaceConcordance.Concat
open Topology Set CircleCount
variable {M Q : Type*} [TopologicalSpace M] {A C : M → Q}

/-- A clopen inclusion of ordered pairs which intertwines the actual swaps. -/
structure Inclusion (A C : M → Q) where
  pair : OrderedDouble A → OrderedDouble C
  embedding : IsEmbedding pair
  clopen : IsClopen (range pair)
  swap : ∀ z, pair z.swap = (pair z).swap

namespace Inclusion
variable (i : Inclusion A C)

def unordered : UnorderedDouble A → UnorderedDouble C :=
  Quotient.map i.pair (by
    intro z w
    change z = w ∨ z.swap = w → i.pair z = i.pair w ∨ (i.pair z).swap = i.pair w
    rw [← i.swap]
    exact Or.imp (congrArg i.pair) (congrArg i.pair))

theorem unordered_mk (z : OrderedDouble A) :
    i.unordered (forgetOrder z) = forgetOrder (i.pair z) := rfl

theorem unordered_cont : Continuous i.unordered :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_quotient_mk'.comp i.embedding.continuous)

theorem unordered_injective : Function.Injective i.unordered := by
  intro a b
  obtain ⟨p⟩ := a
  obtain ⟨q⟩ := b
  change forgetOrder (i.pair p) = forgetOrder (i.pair q) → forgetOrder p = forgetOrder q
  rw [forgetOrder_eq_iff, forgetOrder_eq_iff, ← i.swap]
  exact Or.imp (fun h => i.embedding.injective h) (fun h => i.embedding.injective h)

theorem saturated (z : OrderedDouble C) :
    forgetOrder z ∈ range i.unordered ↔ z ∈ range i.pair := by
  constructor
  · rintro ⟨⟨p⟩,h⟩
    change forgetOrder (i.pair p) = forgetOrder z at h
    rcases (forgetOrder_eq_iff _ _).mp h with rfl | rfl
    · exact mem_range_self _
    · exact ⟨p.swap, i.swap p⟩
  · rintro ⟨p,rfl⟩
    exact ⟨forgetOrder p,rfl⟩

theorem unordered_clopen : IsClopen (range i.unordered) := by
  have hp : IsQuotientMap (forgetOrder (A := C)) := isQuotientMap_quotient_mk'
  have eq : forgetOrder ⁻¹' range i.unordered = range i.pair := Set.ext i.saturated
  exact ⟨hp.isClosed_preimage.mp (eq.symm ▸ i.clopen.isClosed),
    hp.isOpen_preimage.mp (eq.symm ▸ i.clopen.isOpen)⟩

variable [T2Space M]
theorem unordered_embedding : IsOpenEmbedding i.unordered := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap i.unordered_cont i.unordered_injective
  intro s hs
  have hopen : IsOpenEmbedding i.pair := ⟨i.embedding,i.clopen.isOpen⟩
  have eq : i.unordered '' s = forgetOrder '' (i.pair '' (forgetOrder ⁻¹' s)) := by
    ext u
    constructor
    · rintro ⟨⟨z⟩,hz,rfl⟩
      exact ⟨_,⟨z,hz,rfl⟩,rfl⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨_,hz,rfl⟩
  rw [eq]
  exact OrderedDouble.isCoveringMap_forgetOrder.isOpenMap _
    (hopen.isOpenMap _ (hs.preimage continuous_quotient_mk'))

def component := i.unordered_cont.connectedComponentsMap

theorem component_image (k : ConnectedComponents (UnorderedDouble A)) :
    i.unordered '' componentSet k = componentSet (i.component k) := by
  obtain ⟨u,rfl⟩ := ConnectedComponents.surjective_coe k
  change i.unordered '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk u}) =
    ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (i.unordered u)}
  rw [connectedComponents_preimage_singleton, connectedComponents_preimage_singleton]
  refine Subset.antisymm ((isPreconnected_connectedComponent.image _ i.unordered_cont.continuousOn)
    |>.subset_connectedComponent (mem_image_of_mem _ mem_connectedComponent)) ?_
  have incl : connectedComponent (i.unordered u) ⊆ range i.unordered :=
    i.unordered_clopen.connectedComponent_subset (mem_range_self _)
  have hpc : IsPreconnected (i.unordered ⁻¹' connectedComponent (i.unordered u)) := by
    rw [← i.unordered_embedding.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset incl]
    exact isPreconnected_connectedComponent
  intro y hy
  obtain ⟨x,rfl⟩ := incl hy
  exact ⟨x, hpc.subset_connectedComponent (show u ∈ _ from mem_connectedComponent) hy,rfl⟩

theorem component_inj : Function.Injective i.component := by
  intro k l eq
  obtain ⟨u,rfl⟩ := ConnectedComponents.surjective_coe k
  have h : i.unordered u ∈ i.unordered '' componentSet l := by
    rw [i.component_image,← eq]; exact rfl
  obtain ⟨v,hv,hvu⟩ := h
  exact (congrArg ConnectedComponents.mk (i.unordered_injective hvu).symm).trans hv

theorem ordered_image (k : ConnectedComponents (UnorderedDouble A)) :
    i.pair '' orderedOver k = orderedOver (i.component k) := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    change i.unordered (forgetOrder w) ∈ componentSet (i.component k)
    rw [← i.component_image]
    exact ⟨_,hw,rfl⟩
  · intro hz
    change forgetOrder z ∈ componentSet (i.component k) at hz
    rw [← i.component_image] at hz
    obtain ⟨v,hv,he⟩ := hz
    obtain ⟨w,rfl⟩ := (i.saturated z).mp ⟨v,he⟩
    refine ⟨w,?_,rfl⟩
    change forgetOrder w ∈ componentSet k
    rwa [← (i.unordered_injective he : v = forgetOrder w)]

variable {G : Type*} [Group G] {H : Subgroup G} (d : OrderedDouble A → Label H)
  (e : OrderedDouble C → Label H) (labels : ∀ p, e (i.pair p) = d p)

include labels in
theorem eligible_iff (k : ConnectedComponents (UnorderedDouble A)) (c : Coordinate H) :
    (Nonempty (componentSet k ≃ₜ AddCircle (1 : ℝ)) ∧ IsConnected (orderedOver k) ∧
      ∀ z ∈ orderedOver k, d z = c.val) ↔
    (Nonempty (componentSet (i.component k) ≃ₜ AddCircle (1 : ℝ)) ∧
      IsConnected (orderedOver (i.component k)) ∧
      ∀ z ∈ orderedOver (i.component k), e z = c.val) := by
  rw [← i.component_image, ← i.ordered_image]
  have homeo := i.unordered_embedding.isEmbedding.homeomorphImage (componentSet k)
  apply and_congr
  · exact ⟨fun ⟨f⟩ => ⟨homeo.symm.trans f⟩,fun ⟨f⟩ => ⟨homeo.trans f⟩⟩
  · rw [IsConnected, IsConnected, i.embedding.isInducing.isPreconnected_image, image_nonempty]
    simp only [forall_mem_image,labels]

def crossed (labels : ∀ p, e (i.pair p) = d p) (k : Crossed A H d) : Crossed C H e :=
  ⟨(i.component k.val.1,k.val.2), (i.eligible_iff d e labels _ _).mp k.property⟩

theorem crossed_inj : Function.Injective (i.crossed d e labels) := by
  intro k l eq
  apply CircleCount.component_injective
  exact i.component_inj (congrArg (fun c : Crossed C H e => c.val.1) eq)

theorem in_image_iff (c : Crossed C H e) {p : OrderedDouble C} (hp : p ∈ orderedOver c.val.1) :
    c ∈ range (i.crossed d e labels) ↔ p ∈ range i.pair := by
  constructor
  · rintro ⟨k,rfl⟩
    change p ∈ orderedOver (i.component k.val.1) at hp
    rw [← i.ordered_image] at hp
    exact image_subset_range _ _ hp
  · rintro ⟨q,rfl⟩
    let k := ConnectedComponents.mk (forgetOrder q)
    have eq : i.component k = c.val.1 := hp
    have h : Nonempty (componentSet (i.component k) ≃ₜ AddCircle (1 : ℝ)) ∧
        IsConnected (orderedOver (i.component k)) ∧
        ∀ z ∈ orderedOver (i.component k), e z = c.val.2.val := by
      rw [eq]
      exact c.property
    let v : Crossed A H d := ⟨(k,c.val.2),(i.eligible_iff d e labels _ _).mpr h⟩
    exact ⟨v,CircleCount.component_injective eq⟩

end Inclusion

section Split
variable {B : M → Q} [T2Space M]
variable (i : Inclusion A C) (j : Inclusion B C)
  (split : ∀ p, p ∈ range i.pair ↔ p ∉ range j.pair)
  {G : Type*} [Group G] {H : Subgroup G} (a : OrderedDouble A → Label H)
  (b : OrderedDouble B → Label H) (c : OrderedDouble C → Label H)
  (ha : ∀ p, c (i.pair p) = a p) (hb : ∀ p, c (j.pair p) = b p)

include split in
theorem crossed_bijective :
    Function.Bijective (Sum.elim (i.crossed a c ha) (j.crossed b c hb)) := by
  classical
  have partition (k : Crossed C H c) :
      k ∈ range (i.crossed a c ha) ↔ k ∉ range (j.crossed b c hb) := by
    obtain ⟨p,hp⟩ := k.property.2.1.nonempty
    rw [i.in_image_iff a c ha k hp,j.in_image_iff b c hb k hp]
    exact split p
  have separate (x : Crossed A H a) (y : Crossed B H b) :
      i.crossed a c ha x ≠ j.crossed b c hb y :=
    fun e => (partition _).mp (mem_range_self x) ⟨y,e.symm⟩
  constructor
  · rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (i.crossed_inj a c ha e)
    · exact (separate x y e).elim
    · exact (separate y x e.symm).elim
    · exact congrArg Sum.inr (j.crossed_inj b c hb e)
  · intro k
    by_cases h : k ∈ range (j.crossed b c hb)
    · obtain ⟨y,rfl⟩ := h
      exact ⟨Sum.inr y,rfl⟩
    obtain ⟨x,rfl⟩ := (partition k).mpr h
    exact ⟨Sum.inl x,rfl⟩

include split ha hb in
theorem finite_split [Finite (Crossed A H a)] [Finite (Crossed B H b)] :
    Finite (Crossed C H c) := by
  let _ := Fintype.ofFinite (Crossed A H a)
  let _ := Fintype.ofFinite (Crossed B H b)
  exact Finite.of_surjective _ (crossed_bijective i j split a b c ha hb).2

include split ha hb in
theorem genericVector_split [Finite (Crossed A H a)] [Finite (Crossed B H b)]
    [Finite (Crossed C H c)] : genericVector c = genericVector a + genericVector b := by
  classical
  let _ := Fintype.ofFinite (Crossed A H a)
  let _ := Fintype.ofFinite (Crossed B H b)
  let _ := Fintype.ofFinite (Crossed C H c)
  let t := Equiv.ofBijective _ (crossed_bijective i j split a b c ha hb)
  unfold genericVector
  rw [← Equiv.sum_comp t, Fintype.sum_sum_type]
  rfl
end Split
end SurfaceConcordance.Concat
