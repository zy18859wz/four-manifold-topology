module

public import Brunnian.Branched.Cosets

/-! # Separation and countability for a finite covering space -/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set TopologicalSpace Topology

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsCoveringMap p)
include hp

theorem hausdorff [T2Space X] : T2Space E := by
  constructor
  intro u v huv
  by_cases he : p u = p v
  · exact hp.isSeparatedMap u v he huv
  obtain ⟨U,W,hU,hW,hu,hv,h⟩ := t2_separation he
  exact ⟨_,_,hU.preimage hp.continuous,hW.preimage hp.continuous,hu,hv,
    disjoint_left.mpr (fun _ hx hx' => disjoint_left.mp h hx hx')⟩

theorem second_countable [SecondCountableTopology X]
    (hf : ∀ x, Finite ↥(p ⁻¹' {x})) : SecondCountableTopology E := by
  have h (x : X) : ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ SecondCountableTopology (p ⁻¹' U) := by
    obtain ⟨_,U,hx,hU,_,e,_⟩ := hp x
    let := hf x
    exact ⟨U,hx,hU,e.isInducing.secondCountableTopology⟩
  choose U hx hU hc using h
  obtain ⟨s,hs,he⟩ := TopologicalSpace.countable_cover_nhds (fun x => (hU x).mem_nhds (hx x))
  let := hs.to_subtype
  let V (x : s) := p ⁻¹' U x
  let : ∀ x, SecondCountableTopology (V x) := fun x => hc x
  refine secondCountableTopology_of_countable_cover (U := V)
    (fun x => (hU x).preimage hp.continuous) (eq_univ_of_forall (fun z => ?_))
  obtain ⟨x,hxs,hx'⟩ := mem_iUnion₂.mp (show p z ∈ ⋃ x ∈ s, U x by rw [he]; trivial)
  exact mem_iUnion.mpr ⟨⟨x,hxs⟩,hx'⟩

end Brunnian.Classifying
