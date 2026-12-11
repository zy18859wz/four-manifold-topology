import Mathlib.Topology.Algebra.Module.LocallyConvex
import SurfaceConcordance.SpherePaths
import SurfaceConcordance.OrderingCover
import SurfaceConcordance.CircleCount

/-! Crossed circle components of maps from simply connected Hausdorff spaces
give order-two elements in the fundamental group of the target. -/
noncomputable section
namespace SurfaceConcordance

open Topology Filter CircleCount

private theorem locallyPathConnected_of_localHomeomorph
    {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [LocallyPathConnectedSpace B]
    {p : E → B} (h : IsLocalHomeomorph p) : LocallyPathConnectedSpace E := by
  refine ⟨fun x => ?_⟩
  rw [Filter.hasBasis_self]
  intro s hs
  obtain ⟨e, hx, _⟩ := h x
  let x' : e.source := ⟨x, hx⟩
  let := e.isOpenEmbedding_restrict.locallyPathConnectedSpace
  obtain ⟨u, hu, hsub⟩ := (isOpen_isPathConnected_basis x').mem_iff.mp
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hs)
  refine ⟨Subtype.val '' u, ?_, hu.2.2.image continuous_subtype_val, ?_⟩
  · exact (e.open_source.isOpenEmbedding_subtypeVal.isOpenMap _ hu.1).mem_nhds ⟨x', hu.2.1, rfl⟩
  · exact Set.image_subset_iff.mpr hsub

/-- Connected sheet-exchange over a circle gives an actual path from an
ordered pair to its reverse in the deleted square. -/
theorem joined_swap_over_circle {M Q : Type*} [TopologicalSpace M] [T2Space M] {A : M → Q}
    {k : ConnectedComponents (UnorderedDouble A)} {z : OrderedDouble A}
    (hc : Nonempty (componentSet k ≃ₜ AddCircle (1 : ℝ)))
    (hconn : IsConnected (orderedOver k)) (hz : z ∈ orderedOver k) : Joined z z.swap := by
  obtain ⟨e⟩ := hc
  have : LocallyPathConnectedSpace (AddCircle (1 : ℝ)) :=
    (QuotientAddGroup.isQuotientMap_mk _).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (componentSet k) := e.symm.locallyPathConnectedSpace
  let cover := (OrderedDouble.isCoveringMap_forgetOrder (A := A)).restrictPreimage (componentSet k)
  have : LocallyPathConnectedSpace (orderedOver k) :=
    locallyPathConnected_of_localHomeomorph cover.isLocalHomeomorph
  have : ConnectedSpace (orderedOver k) := isConnected_iff_connectedSpace.mp hconn
  have : PathConnectedSpace (orderedOver k) := .of_locallyPathConnectedSpace
  exact (PathConnectedSpace.joined (⟨z,hz⟩ : orderedOver k) ⟨z.swap,swap_mem_orderedOver hz⟩).map
    continuous_subtype_val

/-- A nonidentity coordinate from a crossed circle of a simply connected
source contains an element of order two in the *actual* fundamental group. -/
theorem based_crossed_contains_order_two {M X : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace X] [SimplyConnectedSpace M] (A : C(M, X)) (v : M)
    (H : Subgroup (FundamentalGroup X (A v)))
    (c : Crossed A H (fun z => label H (basedPairElement A v z))) :
    ∃ g : FundamentalGroup X (A v), label H g = c.val.2.val ∧ orderOf g = 2 := by
  obtain ⟨z, hz⟩ := c.property.2.1.nonempty
  have hd := c.property.2.2 z hz
  exact ⟨_, hd, basedPairElement_order_two A v H z
    (joined_swap_over_circle c.property.1 c.property.2.1 hz)
    (fun e => c.val.2.property.2 (hd.symm.trans e))⟩

theorem based_genericVector_vanishes_without_order_two
    {M X : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace X] [SimplyConnectedSpace M]
    (A : C(M, X)) (v : M) (H : Subgroup (FundamentalGroup X (A v)))
    [Finite (Crossed A H (fun z => label H (basedPairElement A v z)))]
    (D : Coordinate H) (no_involution : ∀ g, label H g = D.val → orderOf g ≠ 2) :
    genericVector (fun z => label H (basedPairElement A v z)) D = 0 := by
  rw [genericVector_apply]
  let : IsEmpty {c : Crossed A H (fun z => label H (basedPairElement A v z)) // c.val.2 = D} :=
    ⟨fun c => by
      obtain ⟨g, hg, ho⟩ := based_crossed_contains_order_two A v H c.val
      exact no_involution g (hg.trans (congrArg Subtype.val c.property)) ho⟩
  simp

end SurfaceConcordance
