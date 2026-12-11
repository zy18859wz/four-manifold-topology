import SurfaceConcordance.CircleCount
import SurfaceConcordance.CompactLocus
import SurfaceConcordance.CoverLabels
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Parity for actual maps lifted to a pointed cover. The compactness proof
applies before requiring a one-dimensional manifold structure. Local
connectedness of the distinct-lift locus suffices to make the count finite. -/
noncomputable section
namespace SurfaceConcordance.LiftedCount
open CircleCount
variable {P E X : Type*} [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace X]
  [PathConnectedSpace E] (p : C(E,X)) (b : E) (L : C(P,E))

def mapLabel (z : OrderedDouble (p ∘ L)) : Label (pointedSubgroup p b) :=
  fiberPairLabel p b (L z.val.1) (L z.val.2) z.property.2

abbrev Different := distinctLiftCoincidences p (fun z : P × P => L z.1) (fun z => L z.2)

def toUnordered (z : Different p L) : UnorderedDouble (p ∘ L) :=
  forgetOrder ⟨z.val, fun e => z.property.2 (congrArg L e), z.property.1⟩

theorem continuous_toUnordered : Continuous (toUnordered p L) := by
  apply continuous_quot_mk.comp
  exact continuous_subtype_val.subtype_mk _

/-- Each crossed component with nonidentity label has a representative with
unequal lifts. Distinct such components cannot choose representatives in the
same connected component of the distinct-lift locus. -/
theorem finite_crossed [CompactSpace P] [T2Space X] (hc : IsCoveringMap (p : E → X))
    [LocallyConnectedSpace (Different p L)] :
    Finite (Crossed (p ∘ L) (pointedSubgroup p b) (mapLabel p b L)) := by
  let C := Crossed (p ∘ L) (pointedSubgroup p b) (mapLabel p b L)
  haveI : Finite (ConnectedComponents (Different p L)) :=
    finite_components_distinctLiftCoincidences hc (L.continuous.comp continuous_fst)
      (L.continuous.comp continuous_snd)
  have witness (k : C) : ∃ x : Different p L,
      ConnectedComponents.mk (toUnordered p L x) = k.val.1 := by
    obtain ⟨q,hq⟩ := k.property.2.1.nonempty
    have hne : L q.val.1 ≠ L q.val.2 := by
      intro e
      have hid := (fiberPairLabel_identity_iff p b hc q.property.2).mpr e
      exact k.val.2.property.2 ((k.property.2.2 q hq).symm.trans hid)
    exact ⟨⟨q.val, q.property.2, hne⟩, hq⟩
  choose w hw using witness
  apply Finite.of_injective (fun k : C => ConnectedComponents.mk (w k))
  intro k l h
  apply component_injective
  exact (hw k).symm.trans ((congrArg (continuous_toUnordered p L).connectedComponentsMap h).trans (hw l))

def qGeneric [CompactSpace P] [T2Space X] (hc : IsCoveringMap (p : E → X))
    [LocallyConnectedSpace (Different p L)] : ObstructionVector (pointedSubgroup p b) :=
  letI := finite_crossed p b L hc
  genericVector (mapLabel p b L)

theorem qGeneric_eq_zero_of_real_lift [CompactSpace P] [T2Space X] (hc : IsCoveringMap (p : E → X))
    [LocallyConnectedSpace (Different p L)] (h : C(P,ℝ))
    (hi : Function.Injective fun x => (p (L x),h x)) :
    qGeneric p b L hc = 0 := by
  letI := finite_crossed p b L hc
  exact genericVector_eq_zero_of_height (mapLabel p b L) h h.continuous hi

end SurfaceConcordance.LiftedCount
