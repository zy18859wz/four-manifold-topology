module

public import Brunnian.Partner.Handle
public import Brunnian.Partner.Reassemble

/-! # The partner construction, Lemma 2.3 -/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function Partner

/-- Standard geometric inputs for Lemma 2.3.
No gluing hypothesis concerns the binary operation `PairProduct`. -/
structure PartnerInputs : Prop where
  standard : HandleFacts
  openInteriors : OpenInteriors
  excision : ExcisionInputs
  filling : FillingTheorem
  tubes : TubeIsotopy
  collars : ProductCollarTheorem

/-- Place the new handle in the surviving slot of either collar. -/
theorem PartnerInputs.place (P : PartnerInputs) {H A B : Four} {a : Emb A H}
    {b : Emb H B} {α ν r t l : V → V} {R : Region}
    (model : H.pts = handle) (ha : MapsTo a.f A.pts (int4 H.pts))
    (p : Replacement a b α r) (bbd : BoundaryIso B) (bb : Bijective b.π)
    (hν : Marking B ν) (D : ProductCollar B t ν)
    (ann : AnnulusFacts t l R) (eq : R = handle \ t '' int4 handle)
    (pair : pairShell = R \ l '' int4 handle) :
    ∃ μ, Nonempty (Pieces a B l t μ ν) := by
  obtain ⟨s, hs, bs⟩ := D.slot_iso ann eq model bbd
  have hs' : MapsTo s.f H.pts (int4 B.pts) := by
    rw [hs, model]; exact D.slot_inside ann eq
  obtain ⟨g, hg, _, he⟩ := move_handle P.tubes model b s p.interior hs' bb bs
  obtain ⟨μ, p'⟩ := p.move hs' hg he
  exact ⟨μ, recover_pair P.standard ann eq pair model ha D hν hs p'⟩

/-- Lemma 2.3 with the map of the first summand retained. We construct both
orders with the *same* marking of B. The two markings of A may differ. -/
theorem partner_marked (P : PartnerInputs) {A : Four} (compact : A.Compact)
    (bd : BoundaryIso A) (h : IntoHandle A) :
    ∃ (B H : Four) (μ ν ξ : V → V) (d : PairDiagram A B μ ν H) (a : Emb A H),
      B.Compact ∧ BoundaryIso B ∧ H.pts = handle ∧ d.first = a.f ∧ Bijective a.π ∧
        PairProduct B A ν ξ H := by
  obtain ⟨H, model⟩ := P.standard.model
  have hc : H.Compact := by unfold Body.Compact; rw [model]; exact P.standard.compact
  have hb := P.standard.seamIso model
  obtain ⟨a, ha, ba⟩ := into_closed_handle P.standard model h
  obtain ⟨α, hα⟩ := boundary_marking bd
  have mark : IsDiff α (bd4 A.pts) (bd4 H.pts) := by
    rw [model, P.standard.boundary]
    exact hα
  obtain ⟨B, b, r, cb, p⟩ := P.filling a compact hc hc ha α mark
  obtain ⟨bbd, bb⟩ := replacement_iso P.excision p compact hc bd hb hb ha ba
  obtain ⟨ν, hν⟩ := boundary_marking bbd
  obtain ⟨D, _⟩ := P.collars cb hν (1/2) (1/4) (by norm_num) (by norm_num)
    ∅ isCompact_empty (empty_subset _)
  obtain ⟨E, _⟩ := P.collars cb hν (-(1/2)) (1/4) (by norm_num) (by norm_num)
    ∅ isCompact_empty (empty_subset _)
  obtain ⟨μ, ⟨d⟩⟩ := P.place model ha p bbd bb hν D
    (rightAnnulusFacts P.standard P.openInteriors P.excision) rfl pairShell_right
  obtain ⟨ξ, ⟨e⟩⟩ := P.place model ha p bbd bb hν E
    (leftAnnulusFacts P.standard P.openInteriors P.excision) rfl pairShell_left
  exact ⟨B, H, μ, ν, ξ, d.normal, a, cb, bbd, model, rfl, ba, ⟨e.reverse⟩⟩

/-- Lemma 2.3. We retain the fundamental group isomorphism of the boundary
of the partner, which is also established in the proof in the manuscript. -/
theorem partner (P : PartnerInputs) {A : Four} (compact : A.Compact)
    (bd : BoundaryIso A) (h : IntoHandle A) :
    ∃ (B X : Four) (μ ν : V → V), B.Compact ∧ BoundaryIso B ∧
      Marking A μ ∧ Marking B ν ∧ PairProduct A B μ ν X ∧ Diffeomorphic X.pts handle := by
  obtain ⟨B, H, μ, ν, _, d, _, cb, bbd, model, _, _, _⟩ := partner_marked P compact bd h
  exact ⟨B, H, μ, ν, cb, bbd, d.leftMark, d.rightMark, ⟨d⟩,
    model ▸ Diffeomorphic.refl H.pts⟩

end Brunnian

