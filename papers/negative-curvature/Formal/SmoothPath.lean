module

public import Formal.Tube

@[expose] public section
noncomputable section
open ContDiff Set

namespace Niu

def shift (n : ℤ) (z : Strip) : Strip := (z.1 + n, z.2)

/-- A collared diffeomorphism in the universal tube coordinates. -/
structure StripSmooth (f : Strip ≃ₜ Strip) : Prop where
  sm : ContDiff ℝ ∞ f
  inv : ContDiff ℝ ∞ f.symm
  collar : ∃ r : ℝ, r < 1 ∧ ∀ z : Strip, r ≤ ‖z.2‖ → f z = z

theorem StripSmooth.one : StripSmooth 1 :=
  ⟨contDiff_id, contDiff_id, 0, zero_lt_one, fun _ _ => rfl⟩

theorem StripSmooth.symm {f : Strip ≃ₜ Strip} (hf : StripSmooth f) :
    StripSmooth f.symm := by
  obtain ⟨r,hr,h⟩ := hf.collar
  exact ⟨hf.inv, hf.sm, r, hr, fun z hz => f.symm_apply_eq.mpr (h z hz).symm⟩

theorem StripSmooth.mul {f g : Strip ≃ₜ Strip} (hf : StripSmooth f) (hg : StripSmooth g) :
    StripSmooth (f * g) := by
  obtain ⟨r,hr,h⟩ := hf.collar
  obtain ⟨s,hs,k⟩ := hg.collar
  refine ⟨hf.sm.comp hg.sm, hg.inv.comp hf.inv, max r s, max_lt hr hs, ?_⟩
  intro z hz
  rw [Homeomorph.mul_apply, k z (max_le_iff.mp hz).2, h z (max_le_iff.mp hz).1]

/-- Joint smoothness of an isotopy and its inverse on the closed parameter interval.
Values outside it are auxiliary. All spatial maps act on the full ambient strip. -/
structure SmoothPath (F : ℝ → (Strip ≃ₜ Strip)) : Prop where
  sm : ContDiffOn ℝ ∞ (fun p : ℝ × Strip => F p.1 p.2) (Icc 0 1 ×ˢ univ)
  inv : ContDiffOn ℝ ∞ (fun p : ℝ × Strip => (F p.1).symm p.2) (Icc 0 1 ×ˢ univ)
  collar : ∃ r : ℝ, r < 1 ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ z : Strip, r ≤ ‖z.2‖ → F t z = z

theorem SmoothPath.symm {F : ℝ → (Strip ≃ₜ Strip)} (h : SmoothPath F) :
    SmoothPath (fun t => (F t).symm) := by
  obtain ⟨r,hr,k⟩ := h.collar
  exact ⟨h.inv, h.sm, r, hr, fun t ht z hz => (F t).symm_apply_eq.mpr (k t ht z hz).symm⟩

theorem SmoothPath.const {f : Strip ≃ₜ Strip} (hf : StripSmooth f) :
    SmoothPath (fun _ => f) := by
  obtain ⟨r,hr,h⟩ := hf.collar
  exact ⟨(hf.sm.comp contDiff_snd).contDiffOn, (hf.inv.comp contDiff_snd).contDiffOn,
    r, hr, fun _ _ => h⟩

theorem SmoothPath.slice {F : ℝ → (Strip ≃ₜ Strip)} (h : SmoothPath F) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : StripSmooth (F t) := by
  obtain ⟨r,hr,k⟩ := h.collar
  have j : ContDiff ℝ ∞ (fun z : Strip => (t,z)) := contDiff_const.prodMk contDiff_id
  exact ⟨h.sm.comp_contDiff j (fun _ => ⟨ht, mem_univ _⟩),
    h.inv.comp_contDiff j (fun _ => ⟨ht, mem_univ _⟩), r, hr, k t ht⟩

theorem SmoothPath.mul {F G : ℝ → (Strip ≃ₜ Strip)} (hf : SmoothPath F) (hg : SmoothPath G) :
    SmoothPath (fun t => F t * G t) := by
  obtain ⟨r,hr,h⟩ := hf.collar
  obtain ⟨s,hs,k⟩ := hg.collar
  refine ⟨hf.sm.comp (contDiff_fst.contDiffOn.prodMk hg.sm) (fun _ hp => ⟨hp.1, mem_univ _⟩),
    hg.inv.comp (contDiff_fst.contDiffOn.prodMk hf.inv) (fun _ hp => ⟨hp.1, mem_univ _⟩),
    max r s, max_lt hr hs, ?_⟩
  intro t ht z hz
  rw [Homeomorph.mul_apply, k t ht z (max_le_iff.mp hz).2, h t ht z (max_le_iff.mp hz).1]

end Niu
