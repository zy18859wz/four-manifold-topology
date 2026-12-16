module

public import Brunnian.Bouquet.GraphGlue
public import Brunnian.EdgeCover.Charts

/-!
# Two open sets on a space with attached intervals

The first patch omits the midpoints. The second removes the initial
space, leaving disjoint open intervals. On their overlap each edge
breaks into two open intervals.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet.Graph
open Set Function Topology Filter unitInterval
open EdgeCover

variable {ι X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (F : Graph ι X Y)

def half : I := ⟨1/2,by constructor <;> norm_num⟩

theorem zero_lt_half : (0 : I) < half := by
  change (0 : ℝ) < 1/2
  norm_num

theorem half_lt_one : half < (1 : I) := by
  change (1 : ℝ)/2 < 1
  norm_num

def mids : Set Y := range (fun i => F.arc i half)

variable [Finite ι] [CompactSpace X] [T2Space Y]

theorem open_arcs {U : Set Y} (h : IsOpen (F.incl ⁻¹' U))
    (k : ∀ i, IsOpen (F.arc i ⁻¹' U)) : IsOpen U := by
  have e : Uᶜ = F.incl '' (F.incl ⁻¹' U)ᶜ ∪ ⋃ i, F.arc i '' (F.arc i ⁻¹' U)ᶜ := by
    ext y
    constructor
    · intro z
      rcases F.cover y with ⟨x,rfl⟩|⟨i,t,rfl⟩
      · exact Or.inl ⟨x,z,rfl⟩
      exact Or.inr (mem_iUnion.mpr ⟨i,t,z,rfl⟩)
    · rintro (⟨x,hx,rfl⟩|a)
      · exact hx
      obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp a
      exact ht
  rw [← isClosed_compl_iff,e]
  exact (h.isClosed_compl.isCompact.image F.incl.continuous).isClosed.union
    (isClosed_iUnion_of_finite fun i => ((k i).isClosed_compl.isCompact.image
      (F.arc i).continuous).isClosed)

theorem open_segment (i : ι) {V : Set I} (h : IsOpen V) (l : 0 ∉ V) (r : 1 ∉ V) :
    IsOpen (F.arc i '' V) := by
  have h₀ {s : I} (hs : s ∈ V) : s ≠ 0 := by rintro rfl; exact l hs
  have h₁ {s : I} (hs : s ∈ V) : s ≠ 1 := by rintro rfl; exact r hs
  have away {z : Y} (hz : z ∈ F.arc i '' V) : z ∉ range F.incl := by
    obtain ⟨s,hs,rfl⟩ := hz
    exact F.away i s (h₀ hs) (h₁ hs)
  apply F.open_arcs
  · have e : F.incl ⁻¹' (F.arc i '' V) = ∅ := eq_empty_of_forall_notMem
      fun x hx => away hx (mem_range_self x)
    rw [e]
    exact isOpen_empty
  intro j
  have p {t : I} (ht : t ∈ F.arc j ⁻¹' (F.arc i '' V)) : i = j ∧ t ∈ V := by
    have a : t ≠ 0 := by
      rintro rfl
      exact away ht ⟨_,(F.lo j).symm⟩
    have b : t ≠ 1 := by
      rintro rfl
      exact away ht ⟨_,(F.hi j).symm⟩
    obtain ⟨s,hs,he⟩ := ht
    obtain ⟨k,rfl⟩ := F.unique i j s t (h₀ hs) (h₁ hs) a b he
    exact ⟨k,hs⟩
  by_cases e : i = j
  · subst j
    have ee : F.arc i ⁻¹' (F.arc i '' V) = V :=
      Subset.antisymm (fun _ ht => (p ht).2) (subset_preimage_image _ _)
    rwa [ee]
  have ee : F.arc j ⁻¹' (F.arc i '' V) = ∅ :=
    eq_empty_of_forall_notMem fun _ ht => e (p ht).1
  rw [ee]
  exact isOpen_empty

omit [CompactSpace X] [T2Space Y] [Finite ι] in
theorem vertex_not_mid (x : X) : F.incl x ∉ F.mids := by
  rintro ⟨i,e⟩
  exact F.away i half zero_lt_half.ne' half_lt_one.ne ⟨x,e.symm⟩

omit [CompactSpace X] in
theorem open_first : IsOpen F.midsᶜ :=
  (finite_range _).isClosed.isOpen_compl

omit [Finite ι] in
theorem open_second : IsOpen (range F.incl)ᶜ :=
  (isCompact_range F.incl.continuous).isClosed.isOpen_compl

omit [Finite ι] [CompactSpace X] [T2Space Y] in
theorem patches_cover (y : Y) : y ∈ F.midsᶜ ∨ y ∈ (range F.incl)ᶜ := by
  by_cases h : y ∈ range F.incl
  · obtain ⟨x,rfl⟩ := h
    exact Or.inl (F.vertex_not_mid x)
  exact Or.inr h

end Brunnian.Bouquet.Graph
