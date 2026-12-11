import SurfaceConcordance.GraphBuildNonsep
import Mathlib.Logic.Equiv.Fin.Rotate

/-! A finite patch criterion for a proper map to be a covering. These are
closed subsets of the source. We only require the stated separation and
one-point-fibre conditions locally in the base. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Topology Set
variable {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    {d : ℕ} {f : C(E,Y)} {U : Set Y} {P : Fin d → Set E}

structure LocalSheets (f : C(E,Y)) (U : Set Y) (P : Fin d → Set E) : Prop where
  closed : ∀ i, IsClosed (P i)
  covers : ∀ x, f x ∈ U → ∃ i, x ∈ P i
  unique : ∀ x, f x ∈ U → ∀ i j, x ∈ P i → x ∈ P j → i = j
  onto : ∀ i y, y ∈ U → ∃ x ∈ P i, f x = y
  one : ∀ i x z, f x ∈ U → x ∈ P i → z ∈ P i → f x = f z → x = z

namespace LocalSheets

def enumerate (h : LocalSheets f U P) (y : Y) (hy : y ∈ U) :
    Fin d ≃ ↥(f ⁻¹' {y}) := by
  choose p hp eq using fun i => h.onto i y hy
  let a : Fin d → ↥(f ⁻¹' {y}) := fun i => ⟨p i,eq i⟩
  refine Equiv.ofBijective a ⟨?_,?_⟩
  · intro i j e
    have b : p i = p j := congrArg Subtype.val e
    exact h.unique _ ((eq i).symm ▸ hy) _ _ (hp i) (b.symm ▸ hp j)
  · rintro ⟨z,(hz : f z = y)⟩
    obtain ⟨i,hi⟩ := h.covers z (hz.symm ▸ hy)
    exact ⟨i,Subtype.ext (h.one i (p i) z ((eq i).symm ▸ hy) (hp i) hi ((eq i).trans hz.symm))⟩

theorem neighbourhood (h : LocalSheets f U P) (op : IsOpen U)
    (x : E) (hx : f x ∈ U) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ InjOn f V := by
  obtain ⟨i,hi⟩ := h.covers _ hx
  let T := ⋃ j : {j : Fin d // j ≠ i}, P j.val
  have cl : IsClosed T := isClosed_iUnion_of_finite fun j => h.closed j.val
  have keep (z : E) (hz : z ∈ f ⁻¹' U ∩ Tᶜ) : z ∈ P i := by
    obtain ⟨j,hj⟩ := h.covers z hz.1
    by_cases e : j = i
    · exact e ▸ hj
    · exact (hz.2 (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)).elim
  refine ⟨_,(op.preimage f.continuous).inter cl.isOpen_compl,⟨hx,?_⟩,
    fun a ha b hb => h.one i a b ha.1 (keep a ha) (keep b hb)⟩
  intro mem
  obtain ⟨j,hj⟩ := mem_iUnion.mp mem
  exact j.property (h.unique x hx _ _ hj hi)

theorem open_image [CompactSpace E] [T2Space Y] (h : LocalSheets f U P) (op : IsOpen U)
    (x : E) (hx : f x ∈ U) (V : Set E) (ov : IsOpen V) (hv : x ∈ V) :
    f '' V ∈ 𝓝 (f x) := by
  obtain ⟨i,hi⟩ := h.covers _ hx
  have cl : IsClosed (f '' (P i ∩ Vᶜ)) := f.continuous.isClosedMap _
    ((h.closed i).inter ov.isClosed_compl)
  have m : f x ∈ U ∩ (f '' (P i ∩ Vᶜ))ᶜ := by
    refine ⟨hx,?_⟩
    rintro ⟨a,⟨ha,na⟩,e⟩
    exact na ((h.one i x a hx hi ha e.symm) ▸ hv)
  apply Filter.mem_of_superset ((op.inter cl.isOpen_compl).mem_nhds m)
  rintro y ⟨hy,notin⟩
  obtain ⟨a,ha,e⟩ := h.onto i y hy
  exact ⟨a,Classical.byContradiction fun na => notin ⟨a,⟨ha,na⟩,e⟩,e⟩

theorem covering [CompactSpace E] [T2Space E] [T2Space Y]
    (loc : ∀ y, ∃ (U : Set Y) (P : Fin d → Set E), IsOpen U ∧ y ∈ U ∧ LocalSheets f U P) :
    IsCoveringMap f := by
  have openMap : IsOpenMap f := by
    intro V hv
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨U,P,op,hy,h⟩ := loc (f x)
    exact h.open_image op _ hy V hv hx
  rw [← isLocalHomeomorph_iff_isCoveringMap,isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨U,P,op,hy,h⟩ := loc (f x)
  obtain ⟨V,hV,hx,inj⟩ := h.neighbourhood op x hy
  exact ⟨V,hV.mem_nhds hx,.of_continuous_injective_isOpenMap
    (f.continuous.comp continuous_subtype_val) (injOn_iff_injective.mp inj)
    (openMap.comp hV.isOpenMap_subtype_val)⟩
end LocalSheets
end SurfaceConcordance.GraphBuild
