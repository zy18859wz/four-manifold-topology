module

public import Brunnian.Branched.Counting
public import Mathlib.Topology.Maps.Proper.Basic

/-! # Properness of covering maps with finite fibers -/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

theorem proper_finite_cover {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} (h : IsCoveringMap f) (hf : ∀ x : X, Finite ↥(f ⁻¹' {x})) :
    IsProperMap f := by
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨h.continuous,?_,fun x => (Set.finite_coe_iff.mp (hf x)).isCompact⟩
  intro A hA
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨_,U,hxU,hU,_,e,he⟩ := h x
  let := hf x
  let B : Set U := Prod.fst '' (e '' (Subtype.val ⁻¹' A))
  have hB : IsClosed B := isClosedMap_fst_of_compactSpace _
    (e.isClosedMap _ (hA.preimage continuous_subtype_val))
  have heq (y : U) : y ∈ B ↔ y.val ∈ f '' A := by
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨z,hz,(he z).symm⟩
    · rintro ⟨z,hz,hzy⟩
      let w : ↥(f ⁻¹' U) := ⟨z,show f z ∈ U from hzy.symm ▸ y.property⟩
      exact ⟨e w,⟨w,hz,rfl⟩,Subtype.ext ((he w).trans hzy)⟩
  refine ⟨Subtype.val '' Bᶜ,?_,hU.isOpenEmbedding_subtypeVal.isOpenMap _ hB.isOpen_compl,
    ⟨⟨x,hxU⟩,fun h => hx ((heq _).mp h),rfl⟩⟩
  rintro _ ⟨y,hy,rfl⟩
  exact fun h => hy ((heq y).mpr h)

theorem SmoothCoverOn.proper {f : V → V} {X Y : Region} {d : ℕ}
    (h : SmoothCoverOn d f X Y) : IsProperMap (h.maps.restrict f X Y) := by
  apply proper_finite_cover h.cover
  intro y
  let : Finite (FiberOn f X y.val) := (h.degree _ y.property).1
  exact Finite.of_equiv (FiberOn f X y.val) (toFiber h.maps y)

end Brunnian
