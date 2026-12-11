import SurfaceConcordance.ContinuousLaws
import Mathlib.GroupTheory.QuotientGroup.Basic
noncomputable section
namespace SurfaceConcordance
open scoped Manifold ContDiff
namespace Geometric
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X] [T2Space S] [T2Space X]
  [SecondCountableTopology S] [SecondCountableTopology X] [CompactSpace S]
  [PathConnectedSpace S] [LocallyPathConnectedSpace S] {f g : C(S,X)}
  {v : S} {x : X} {b : Path x (f v)} (C : SubgroupCover x (surfaceImage f v b))
  (fi : Function.Injective f) (gi : Function.Injective g)
  (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)

/-- Change basepoint through the specified pointed covering to express the
obstruction in the manuscript's literal image subgroup. -/
def markedValue (A : Track f g) : ObstructionVector (surfaceImage f v b) :=
  C.vectorEquiv (continuousQLift A C.projection C.point C.covering (C.preferred f v b)
    (C.preferred_spec f v b).2.1 fi gi sf sg)

theorem prepend_value (L : Track f f) (A : Track f g) (hl : (EndMark.loopMark f v b C).IsMarked L) :
    markedValue C fi gi sf sg (Concat.concat L A) =
      markedValue C fi fi sf sf L + markedValue C fi gi sf sg A := by
  unfold markedValue
  rw [continuousQLift_concat L A C.projection C.point C.covering _ _ (C.preferred_spec f v b).2.1 (C.preferred_spec f v b).2.1 fi fi gi sf sf sg hl,map_add]

theorem difference_value (m : EndMark f g v b C) (A B : Track f g) (ha : m.IsMarked A)
    (hb : m.IsMarked B) :
    markedValue C fi fi sf sf (Concat.concat A B.reversed) =
      markedValue C fi gi sf sg A + markedValue C fi gi sf sg B := by
  unfold markedValue
  rw [continuousQLift_concat A B.reversed C.projection C.point C.covering _ m.terminal _ m.projects
    fi gi fi sf sg sf ha,continuousQLift_reversed B C.projection C.point C.covering _ m.terminal _
    m.projects fi gi sf sg hb,map_add]

/-- Subgroup described by all returning tracks in the actual preferred cover. -/
def returningValues : AddSubgroup (ObstructionVector (surfaceImage f v b)) where
  carrier := {w | ∃ A : Track f f, (EndMark.loopMark f v b C).IsMarked A ∧ markedValue C fi fi sf sf A = w}
  zero_mem' := by
    let m := EndMark.loopMark f v b C
    obtain ⟨A,ha⟩ := m.exists_marked
    refine ⟨Concat.concat A A.reversed,m.loop_of_marked ha ha,?_⟩
    rw [difference_value C fi fi sf sf m A A ha ha,ZModModule.add_self]
  add_mem' := by
    rintro a b ⟨A,ha,rfl⟩ ⟨B,hb,rfl⟩
    exact ⟨Concat.concat A B,(EndMark.loopMark f v _ C).prepend_loop ha hb,prepend_value C fi fi sf sf A B ha⟩
  neg_mem' := by
    intro a h
    have e : -a = a := neg_eq_iff_add_eq_zero.mpr (ZModModule.add_self _)
    rwa [e]

/-- Every value on a marked track and every value in the displayed coset
has an actual track witness. -/
theorem marked_values_eq (m : EndMark f g v b C) (A : Track f g) (ha : m.IsMarked A) :
    {w | ∃ B : Track f g, m.IsMarked B ∧ markedValue C fi gi sf sg B = w} =
    {w | ∃ r ∈ returningValues C fi sf, w = markedValue C fi gi sf sg A + r} := by
  ext w
  constructor
  · rintro ⟨B,hb,rfl⟩
    refine ⟨_,⟨Concat.concat B A.reversed,m.loop_of_marked hb ha,rfl⟩,?_⟩
    rw [difference_value C fi gi sf sg m B A hb ha,add_left_comm,ZModModule.add_self,add_zero]
  · rintro ⟨r,⟨L,hl,rfl⟩,rfl⟩
    exact ⟨Concat.concat L A,m.prepend_loop hl ha,(prepend_value C fi gi sf sg L A hl).trans (add_comm _ _)⟩

def markedClass (m : EndMark f g v b C) :
    ObstructionVector (surfaceImage f v b) ⧸ returningValues C fi sf :=
  QuotientAddGroup.mk (markedValue C fi gi sf sg m.exists_marked.choose)

theorem markedClass_eq (m : EndMark f g v b C) (A : Track f g) (ha : m.IsMarked A) :
    markedClass C fi gi sf sg m = QuotientAddGroup.mk (markedValue C fi gi sf sg A) := by
  let B := m.exists_marked.choose
  have hB := m.exists_marked.choose_spec
  apply QuotientAddGroup.eq.mpr
  have h : -markedValue C fi gi sf sg B = markedValue C fi gi sf sg B :=
    neg_eq_iff_add_eq_zero.mpr (ZModModule.add_self _)
  change -markedValue C fi gi sf sg B + markedValue C fi gi sf sg A ∈ _
  rw [h]
  exact ⟨Concat.concat B A.reversed,m.loop_of_marked hB ha,difference_value C fi gi sf sg m B A hB ha⟩

theorem markedClass_zero_iff (m : EndMark f g v b C) :
    markedClass C fi gi sf sg m = 0 ↔ ∃ B : Track f g, m.IsMarked B ∧ markedValue C fi gi sf sg B = 0 := by
  obtain ⟨A,ha⟩ := m.exists_marked
  constructor
  · intro h
    rw [markedClass_eq C fi gi sf sg m A ha] at h
    have mem := (QuotientAddGroup.eq_zero_iff _).mp h
    have h0 : (0 : ObstructionVector _) ∈ {w | ∃ r ∈ returningValues C fi sf, w = markedValue C fi gi sf sg A + r} :=
      ⟨_,mem,(ZModModule.add_self _).symm⟩
    rwa [← marked_values_eq C fi gi sf sg m A ha] at h0
  · rintro ⟨B,hB,e⟩
    rw [markedClass_eq C fi gi sf sg m B hB,e]; rfl
end Geometric
end SurfaceConcordance
