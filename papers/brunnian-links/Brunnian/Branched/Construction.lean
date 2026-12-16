module

public import Brunnian.Branched.Analytic

/-!
# Constructing the cyclic branched map

Choose a marked exterior parametrization downstairs. Use the product
cover on the opposite solid handle in the round decomposition upstairs.
The complex power maps agree at the seam. The smooth collar adjustment
changes only the choice of the upper cap coordinates.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

namespace Branched

variable {u v q : V → V} {d : ℕ}

structure Models : Prop where
  links : LinkInputs
  shapes : Basis.Shapes
  round : Nonempty Basis.RoundModel
  extension : HandleExtension
  collars : MatchCollars


theorem cut_tube (P : LinkInputs) (h : IsEmb u cap (int4 (sphere 4))) :
    ∃ X O : Four, X.pts = sphere 4 \ u '' int4 cap ∧ O.pts = sphere 4 \ u '' belt ∧
      X.Compact ∧ bd4 X.pts = u '' seam := by
  obtain ⟨S,hS,hs,_⟩ := P.round
  have t : Tubes cap S.pts (fun _ : Unit => u) := by
    rw [hS]
    exact ⟨fun _ => h,fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
  obtain ⟨X,O,hX,hO,hc,he⟩ := P.cut hs t
  exact ⟨X,O,by simpa only [hS,drill_single] using hX,
    by simpa only [hS,iUnion_const] using hO,hc,by simpa only [iUnion_const] using he⟩

theorem marked_exterior (P : LinkInputs) (S : Basis.Shapes) (L : HandleExtension)
    (h : IsEmb u cap (int4 (sphere 4)))
    (hE : Diffeomorphic (sphere 4 \ u '' int4 cap) handle) :
    ∃ e, IsDiff e handle (sphere 4 \ u '' int4 cap) ∧ EqOn e u seam := by
  obtain ⟨E,_,hE',_,_,hb⟩ := cut_tube P h
  rw [← hE'] at hE ⊢
  obtain ⟨k,hk⟩ := hE
  obtain ⟨a,ha,hak,_⟩ := hk.inverse_exists
  have hs : IsDiff k (u '' seam) seam := by
    have he : IsDiff k (bd4 E.pts) (bd4 handle) := hk.on_edge 4
    rwa [hb,S.handleFace] at he
  obtain ⟨g,hg,he⟩ := L (k ∘ u) (hs.comp (h.on_image Basis.seam_cap rfl))
  refine ⟨a ∘ g,ha.comp hg,fun z hz => ?_⟩
  exact (congrArg a (he hz)).trans
    (hak (edge_subset (hb.symm ▸ show u z ∈ u '' seam from ⟨z,hz,rfl⟩)))

@[simp] theorem locus_single (u : Unit → V → V) (K : Region) :
    locus u K = u () '' K := by
  ext x
  exact ⟨fun h => (mem_iUnion.mp h).elim fun _ hx => hx, fun h => mem_iUnion.mpr ⟨(),h⟩⟩

theorem full_cap (S : Basis.Shapes) (M : Basis.RoundModel)
    {e k a : V → V} (he : IsDiff e handle (M.S.pts \ u '' int4 cap))
    (heq : EqOn e u seam) (hk : LeftInvOn k M.other handle)
    (ha : IsDiff a cap cap) (hd : d ≠ 0)
    (hq : EqOn q (e ∘ normalPower d ∘ k) (M.S.pts \ M.c '' int4 cap))
    (hchart : ∀ z ∈ cap, q (M.c (a z)) = u (normalPower d z)) :
    ∀ x ∈ M.S.pts, q x ∈ u '' cap ↔ x ∈ (M.c ∘ a) '' cap := by
  intro x hx
  constructor
  · intro h
    rw [image_comp,ha.image]
    by_cases hin : x ∈ M.c '' int4 cap
    · exact image_mono inside_subset hin
    have h₁ : x ∈ M.S.pts \ M.c '' int4 cap := ⟨hx,hin⟩
    obtain ⟨y,hy,rfl⟩ := M.exterior.onto h₁
    rw [hq h₁,comp_apply,comp_apply,hk hy] at h
    obtain ⟨z,hz,he'⟩ := h
    have hp := (power_handle hd).mpr hy
    have hf : z ∈ bd4 cap := ⟨hz,fun hi => (he.maps hp).2 ⟨z,hi,he'⟩⟩
    rw [S.capFace] at hf
    have he'' := he.inj (Basis.seam_handle hf) hp ((heq hf).trans he')
    have hseam := (power_seam hd).mp (he'' ▸ hf)
    exact ⟨y,Basis.seam_cap hseam,(M.equator hseam).symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,(power_cap hd).mpr hz,(hchart z hz).symm⟩

end Branched

open Branched in
/-- Any prescribed tube with standard exterior admits the specified
cyclic cover on a round four-sphere. -/
theorem cyclic_branched_exists (H : Branched.Models) {u : V → V}
    (hu : IsEmb u cap (int4 (sphere 4))) (hE : Diffeomorphic (sphere 4 \ u '' int4 cap) handle)
    {d : ℕ} (hd : 2 ≤ d) : ∃ v q, CyclicBranched u v q d := by
  obtain ⟨M⟩ := H.round
  obtain ⟨E,O,hE',hO,_,_⟩ := cut_tube H.links hu
  obtain ⟨e,he,heq⟩ := marked_exterior H.links H.shapes H.extension hu hE
  rw [← M.pts] at hu he hE' hO
  obtain ⟨k,hk,hk₁,_⟩ := M.exterior.inverse_exists
  let f := e ∘ normalPower d ∘ k
  have t : Tubes cap M.S.pts (fun _ : Unit => M.c) :=
    ⟨fun _ => M.emb,fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
  have r : Tubes cap M.S.pts (fun _ : Unit => u) :=
    ⟨fun _ => hu,fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
  have hf : SmoothCoverOn d f (drill cap M.S.pts (fun _ : Unit => M.c))
      (drill cap M.S.pts (fun _ : Unit => u)) := by
    rw [drill_single,drill_single]
    exact ((handle_cover complexSheets hd).pre hk).post he
  have hseam (z : V) (hz : z ∈ bd4 cap) : f (M.c z) = u (normalPower d z) := by
    rw [H.shapes.capFace] at hz
    unfold f
    rw [comp_apply,comp_apply,← M.equator hz,hk₁ (Basis.seam_handle hz)]
    exact heq ((power_seam (by omega : d ≠ 0)).mpr hz)
  obtain ⟨q,a,ha,hq,hg,hs,hm,haway,hext⟩ := join H.collars M.closed M.closed
    H.shapes.capMan H.shapes.capCpt H.shapes.beltCpt H.shapes.beltInt t r hf
    id (fun _ => normalPower d) (fun _ => cap_piece complexSheets H.shapes hd)
    (fun _ => hseam)
    (by rw [drill_single,← hE']; exact E.isConnected.nonempty)
    (by rw [locus_single,← hO]; exact O.isConnected.isPreconnected)
  rw [drill_single] at hq
  rw [drill_single,drill_single] at hext
  rw [locus_single,locus_single] at haway
  have hfull := full_cap H.shapes M he heq hk₁ (ha ()).1
    (by omega : d ≠ 0) hq (hg ())
  have hext' : SmoothCoverOn d q (M.S.pts \ (M.c ∘ a ()) '' int4 cap)
      (M.S.pts \ u '' int4 cap) := by
    rw [image_comp,show a () '' int4 cap = int4 cap from (ha ()).1.image_inside 4]
    exact hext
  have hv := M.emb.comp (ha ()).1.toIsEmb
  rw [M.pts] at hu hv hm hs hfull hext' haway
  exact ⟨M.c ∘ a (),q,hd,hu,hv,hm,hs,hg (),hfull,hext',haway⟩

end Brunnian
