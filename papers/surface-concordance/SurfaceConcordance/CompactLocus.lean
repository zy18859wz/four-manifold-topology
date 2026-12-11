import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Connected.LocallyConnected

/-! The selected lift, and not just the projected map, determines the part of
the double locus that stays away from the diagonal. -/
namespace SurfaceConcordance

variable {P E X : Type*} [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace X]
variable [T2Space X] {p : E → X}

/-- Projected coincidence with unequal chosen lifts. The parameter space may
be a deleted-pair problem before removing its diagonal, or may include a
homotopy parameter shared by the two evaluations. -/
def distinctLiftCoincidences (p : E → X) (f g : P → E) : Set P :=
  {x | p (f x) = p (g x) ∧ f x ≠ g x}

theorem isClosed_distinctLiftCoincidences (hp : IsCoveringMap p) {f g : P → E}
    (hf : Continuous f) (hg : Continuous g) : IsClosed (distinctLiftCoincidences p f g) := by
  classical
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  by_cases he : p (f x) = p (g x)
  · have he' : f x = g x := by
      by_contra hn
      exact hx ⟨he, hn⟩
    obtain ⟨U, hU, hfx, hi⟩ := hp.isLocalHomeomorph.isLocallyInjective (f x)
    refine ⟨f ⁻¹' U ∩ g ⁻¹' U, ?_, (hU.preimage hf).inter (hU.preimage hg), hfx, (show g x ∈ U by simpa only [← he'] using hfx)⟩
    intro y hy hc
    exact hc.2 (hi hy.1 hy.2 hc.1)
  · refine ⟨{y | p (f y) ≠ p (g y)}, ?_, ?_, he⟩
    · intro y hy hc
      exact hy hc.1
    · exact (isClosed_eq (hp.continuous.comp hf) (hp.continuous.comp hg)).isOpen_compl

theorem isCompact_distinctLiftCoincidences [CompactSpace P] (hp : IsCoveringMap p)
    {f g : P → E} (hf : Continuous f) (hg : Continuous g) :
    IsCompact (distinctLiftCoincidences p f g) :=
  (isClosed_distinctLiftCoincidences hp hf hg).isCompact

/-- The compactness assertion of Lemma 2.3, phrased with the chosen lift
rather than a double-coset representative. The ambient square is compact. -/
theorem isCompact_doublePairs_of_distinct_lifts [CompactSpace P] (hp : IsCoveringMap p)
    {L : P → E} (hL : Continuous L) :
    IsCompact {z : P × P | p (L z.1) = p (L z.2) ∧ L z.1 ≠ L z.2} :=
  isCompact_distinctLiftCoincidences hp (hL.comp continuous_fst) (hL.comp continuous_snd)

theorem finite_components_distinctLiftCoincidences [CompactSpace P]
    (hp : IsCoveringMap p) {f g : P → E} (hf : Continuous f) (hg : Continuous g)
    [LocallyConnectedSpace (distinctLiftCoincidences p f g)] :
    Finite (ConnectedComponents (distinctLiftCoincidences p f g)) := by
  haveI : CompactSpace (distinctLiftCoincidences p f g) :=
    isCompact_iff_compactSpace.mp (isCompact_distinctLiftCoincidences hp hf hg)
  infer_instance

end SurfaceConcordance
