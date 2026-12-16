module

public import Brunnian.Partner.Regroup

/-! # Compact subsets of the interior lie inside essential handles -/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function Partner

/-- The compact-set property needed for the nested exhaustion. -/
def CofinalHandles (H A : Four) : Prop :=
  ∀ C : Region, IsCompact C → C ⊆ int4 A.pts →
    ∃ j : Emb H A, MapsTo j.f H.pts (int4 A.pts) ∧ Bijective j.π ∧
      C ⊆ j.f '' int4 H.pts

/-- The core compression factors through the left grouping. This both
locates the compact set and computes the fundamental group map. -/
theorem cofinal_handles (P : RegroupingInputs) {A : Four} (ca : A.Compact)
    (ba : BoundaryIso A) (h : IntoHandle A) :
    ∃ H : Four, H.pts = handle ∧ CofinalHandles H A := by
  obtain ⟨B, H, μ, ν, ξ, d, a, cb, _, model, ha, bi, ⟨e⟩⟩ := partner_marked P.partner ca ba h
  obtain ⟨b, s, F, u, hF, hout, hin⟩ := right_side P model e
  have std := P.partner.standard
  refine ⟨H, model, ?_⟩
  intro C hc hc'
  obtain ⟨D, hd⟩ := P.partner.collars ca d.leftMark (-(1/2)) (1/8)
    (by norm_num) (by norm_num) C hc hc'
  have p := regroup std u hout hin D d.leftMark d.rightMark hF
  obtain ⟨j, hj, eq⟩ := embed_pair std P.partner.openInteriors P.partner.excision
    P.glue ca cb (handle_compact std model) ba d p
  refine ⟨j, hj, ?_, ?_⟩
  · apply iso_after j a bi
    apply same_iso D.core _ _ D.core_iso
    rw [ha] at eq
    exact eq.symm
  · intro x hx
    have hx' := inside_subset (hc' hx)
    exact ⟨_, d.firstEmb.maps hx', (eq hx').trans (hd hx)⟩

end Brunnian

