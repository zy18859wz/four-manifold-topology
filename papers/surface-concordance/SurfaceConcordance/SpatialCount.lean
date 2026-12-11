import SurfaceConcordance.CircleCount
import SurfaceConcordance.CoverLabels
import SurfaceConcordance.CompactLocus
import SurfaceConcordance.Tracks
import Mathlib.Topology.Connected.TotallyDisconnected

/-! In §2 the two preimages must have the same image under the entire track.
The group used for their label is the fundamental group of the spatial
target. The last coordinate of a track is not assumed level-preserving. -/
noncomputable section
namespace SurfaceConcordance.SpatialCount
open CircleCount

variable {M E X : Type*} [TopologicalSpace M] [TopologicalSpace E] [TopologicalSpace X]
variable (p : C(E,X)) (v : E) (A : C(M,X × I)) (L : C(M,E))
variable (hL : ∀ z, p (L z) = (A z).1)

def Different : Set (M × M) := {z | A z.1 = A z.2 ∧ L z.1 ≠ L z.2}

include hL in
theorem spatialEq (q : OrderedDouble A) : p (L q.val.1) = p (L q.val.2) :=
  (hL _).trans ((congrArg Prod.fst q.property.2).trans (hL _).symm)

def mapLabel [PathConnectedSpace E] (q : OrderedDouble A) : Label (pointedSubgroup p v) :=
  fiberPairLabel p v (L q.val.1) (L q.val.2) (spatialEq p A L hL q)

include hL in
theorem isClosed_different [T2Space X] (hc : IsCoveringMap (p : E → X)) :
    IsClosed (Different A L) := by
  have hs := isClosed_distinctLiftCoincidences hc (L.continuous.comp continuous_fst)
    (L.continuous.comp continuous_snd)
  have ht := isClosed_eq ((continuous_snd.comp A.continuous).comp continuous_fst)
    ((continuous_snd.comp A.continuous).comp continuous_snd)
  convert hs.inter ht using 1
  ext z
  change (A z.1 = A z.2 ∧ L z.1 ≠ L z.2) ↔
    (p (L z.1) = p (L z.2) ∧ L z.1 ≠ L z.2) ∧ (A z.1).2 = (A z.2).2
  simp only [hL, Prod.ext_iff]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

def toUnordered (q : Different A L) : UnorderedDouble A :=
  forgetOrder ⟨q.val, fun e => q.property.2 (congrArg L e), q.property.1⟩

theorem continuous_toUnordered : Continuous (toUnordered A L) :=
  continuous_quot_mk.comp (continuous_subtype_val.subtype_mk _)

variable [PathConnectedSpace E]

theorem finite_crossed [CompactSpace M] [T2Space X] (hc : IsCoveringMap (p : E → X))
    [LocallyConnectedSpace (Different A L)] :
    Finite (Crossed A (pointedSubgroup p v) (mapLabel p v A L hL)) := by
  let C := Crossed A (pointedSubgroup p v) (mapLabel p v A L hL)
  haveI : CompactSpace (Different A L) := isCompact_iff_compactSpace.mp
    (isClosed_different p A L hL hc).isCompact
  have witness (k : C) : ∃ x : Different A L,
      ConnectedComponents.mk (toUnordered A L x) = k.val.1 := by
    obtain ⟨q,hq⟩ := k.property.2.1.nonempty
    have hne : L q.val.1 ≠ L q.val.2 := by
      intro e
      have hid := (fiberPairLabel_identity_iff p v hc (spatialEq p A L hL q)).mpr e
      exact k.val.2.property.2 ((k.property.2.2 q hq).symm.trans hid)
    exact ⟨⟨q.val, q.property.2, hne⟩, hq⟩
  choose w hw using witness
  apply Finite.of_injective (fun k : C => ConnectedComponents.mk (w k))
  intro k l h
  apply component_injective
  exact (hw k).symm.trans ((congrArg (continuous_toUnordered A L).connectedComponentsMap h).trans (hw l))

theorem locallyConstant [LocallyPathConnectedSpace X] (hc : IsCoveringMap (p : E → X)) :
    IsLocallyConstant (mapLabel p v A L hL) :=
  fiberPairLabel_locallyConstant_of_localHomeomorph p v hc.isLocalHomeomorph
    ⟨_, L.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩
    ⟨_, L.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩ _

theorem counted_iff [LocallyPathConnectedSpace X] (hc : IsCoveringMap (p : E → X))
    (k : ConnectedComponents (UnorderedDouble A)) :
    (∃! c : Crossed A (pointedSubgroup p v) (mapLabel p v A L hL), c.val.1 = k) ↔
    Nonempty (componentSet k ≃ₜ AddCircle (1 : ℝ)) ∧ IsConnected (orderedOver k) ∧
      ∃ z ∈ orderedOver k, L z.val.1 ≠ L z.val.2 := by
  constructor
  · rintro ⟨c,rfl,_⟩
    obtain ⟨z,hz⟩ := c.property.2.1.nonempty
    exact ⟨c.property.1,c.property.2.1,z,hz,fun e => c.val.2.property.2
      ((c.property.2.2 z hz).symm.trans
        ((fiberPairLabel_identity_iff p v hc (spatialEq p A L hL z)).mpr e))⟩
  · rintro ⟨circle,conn,z,hz,hne⟩
    have const {u w : OrderedDouble A} (hu : u ∈ orderedOver k) (hw : w ∈ orderedOver k) :
        mapLabel p v A L hL u = mapLabel p v A L hL w :=
      (locallyConstant p v A L hL hc).apply_eq_of_isPreconnected conn.isPreconnected hu hw
    let D : Coordinate (pointedSubgroup p v) := ⟨mapLabel p v A L hL z,
      (fiberPairLabel_swap p v (spatialEq p A L hL z)).symm.trans (const (swap_mem_orderedOver hz) hz),
      fun h => hne ((fiberPairLabel_identity_iff p v hc (spatialEq p A L hL z)).mp h)⟩
    let c : Crossed A (pointedSubgroup p v) (mapLabel p v A L hL) :=
      ⟨(k,D),circle,conn,fun _ hw => const hw hz⟩
    exact ⟨c,rfl,fun _ h => component_injective h⟩

def qGeneric [CompactSpace M] [T2Space X] (hc : IsCoveringMap (p : E → X))
    [LocallyConnectedSpace (Different A L)] : ObstructionVector (pointedSubgroup p v) :=
  letI := finite_crossed p v A L hL hc
  genericVector (mapLabel p v A L hL)

theorem qGeneric_apply [CompactSpace M] [T2Space X] (hc : IsCoveringMap (p : E → X))
    [LocallyConnectedSpace (Different A L)] (d : Coordinate (pointedSubgroup p v)) :
    qGeneric p v A L hL hc d =
      (Nat.card {k : Crossed A (pointedSubgroup p v) (mapLabel p v A L hL) // k.val.2 = d} : ZMod 2) := by
  letI := finite_crossed p v A L hL hc
  exact genericVector_apply _ _

theorem qGeneric_eq_zero_of_real_lift [CompactSpace M] [T2Space X] (hc : IsCoveringMap (p : E → X))
    [LocallyConnectedSpace (Different A L)] (h : C(M,ℝ))
    (hi : Function.Injective fun x => (A x,h x)) : qGeneric p v A L hL hc = 0 := by
  letI := finite_crossed p v A L hL hc
  exact genericVector_eq_zero_of_height _ h h.continuous hi

/-- The obstruction count of a collared, possibly non-level-preserving track with
its chosen spatial lift, before extension via generic approximation. -/
def trackVector {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space X]
    {F₀ F₁ : C(S,X)} (T : Track F₀ F₁) (L₀ : C(S × I,E)) (lift : ∀ z, p (L₀ z) = (T.map z).1)
    (hc : IsCoveringMap (p : E → X)) [LocallyConnectedSpace (Different T.map L₀)] :
    ObstructionVector (pointedSubgroup p v) := qGeneric p v T.map L₀ lift hc

end SurfaceConcordance.SpatialCount
