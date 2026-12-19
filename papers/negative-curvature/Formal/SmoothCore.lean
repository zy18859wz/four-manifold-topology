module

public import Formal.SmoothPath

@[expose] public section
noncomputable section
open ContDiff Set

namespace Niu

abbrev StripCyl := ℝ × Strip
abbrev CylMap := StripCyl ≃ₜ StripCyl

/-- A cylinder map in the universal coordinates. Outside the parameter interval
we extend by the two constant tracks, with smoothness only up to the time faces.
The first coordinate need not be preserved in the open cylinder. -/
structure PseudoOnStrip (f : Strip ≃ₜ Strip) (P : CylMap) : Prop where
  sm : ContDiffOn ℝ ∞ P (Icc 0 1 ×ˢ univ)
  inv : ContDiffOn ℝ ∞ P.symm (Icc 0 1 ×ˢ univ)
  bot : ∀ t : ℝ, t ≤ 0 → ∀ z, P (t,z) = (t,z)
  top : ∀ t : ℝ, 1 ≤ t → ∀ z, P (t,z) = (t,f z)
  collar : ∃ r : ℝ, r < 1 ∧ ∀ (t : ℝ) (z : Strip), r ≤ ‖z.2‖ → P (t,z) = (t,z)
  shift : ∀ (n : ℤ) (t : ℝ) (z : Strip),
    P (t,shift n z) = ((P (t,z)).1,shift n (P (t,z)).2)

namespace PseudoOnStrip

variable {f g : Strip ≃ₜ Strip} {P Q : CylMap}

theorem one : PseudoOnStrip 1 1 :=
  ⟨contDiff_id.contDiffOn, contDiff_id.contDiffOn, fun _ _ _ => rfl,
    fun _ _ _ => rfl, ⟨0, zero_lt_one, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩

theorem symm (h : PseudoOnStrip f P) : PseudoOnStrip f.symm P.symm := by
  obtain ⟨r,hr,k⟩ := h.collar
  refine ⟨h.inv, h.sm, fun t ht z => P.symm_apply_eq.mpr (h.bot t ht z).symm, ?_, ⟨r, hr,
    fun t z hz => P.symm_apply_eq.mpr (k t z hz).symm⟩, ?_⟩
  · intro t ht z
    apply P.symm_apply_eq.mpr
    rw [h.top _ ht, f.apply_symm_apply]
  · intro n t z
    apply P.symm_apply_eq.mpr
    rw [h.shift, Prod.mk.eta, P.apply_symm_apply]

theorem time (h : PseudoOnStrip f P) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (z : Strip) :
    (P (t,z)).1 ∈ Icc (0:ℝ) 1 := by
  constructor
  · by_contra! hlt
    have hh := h.symm.bot _ hlt.le (P (t,z)).2
    rw [Prod.mk.eta, P.symm_apply_apply] at hh
    exact hlt.not_ge ((congrArg Prod.fst hh) ▸ ht.1)
  · by_contra! hlt
    have hh := h.symm.top _ hlt.le (P (t,z)).2
    rw [Prod.mk.eta, P.symm_apply_apply] at hh
    exact hlt.not_ge ((congrArg Prod.fst hh) ▸ ht.2)

theorem maps (h : PseudoOnStrip f P) :
    MapsTo P (Icc 0 1 ×ˢ univ) (Icc 0 1 ×ˢ univ) :=
  fun q hq => ⟨h.time q.1 hq.1 q.2, mem_univ _⟩

theorem disk (h : PseudoOnStrip f P) (t : ℝ) (z : Strip) (hz : ‖z.2‖ ≤ 1) :
    ‖(P (t,z)).2.2‖ ≤ 1 := by
  by_contra! hlt
  obtain ⟨r,hr,k⟩ := h.symm.collar
  have hh := k (P (t,z)).1 (P (t,z)).2 (hr.trans hlt).le
  rw [Prod.mk.eta, P.symm_apply_apply] at hh
  exact hlt.not_ge (by rw [← hh]; exact hz)

theorem mul (h : PseudoOnStrip f P) (k : PseudoOnStrip g Q) :
    PseudoOnStrip (f*g) (P*Q) := by
  obtain ⟨r,hr,hf⟩ := h.collar
  obtain ⟨s,hs,hg⟩ := k.collar
  refine ⟨h.sm.comp k.sm k.maps, k.inv.comp h.inv h.symm.maps, ?_, ?_,
    ⟨max r s, max_lt hr hs, ?_⟩, ?_⟩
  · intro t ht z
    rw [Homeomorph.mul_apply, k.bot _ ht, h.bot _ ht]
  · intro t ht z
    rw [Homeomorph.mul_apply, k.top _ ht, h.top _ ht, Homeomorph.mul_apply]
  · intro t z hz
    rw [Homeomorph.mul_apply, hg _ _ (max_le_iff.mp hz).2, hf _ _ (max_le_iff.mp hz).1]
  · intro n t z
    simp only [Homeomorph.mul_apply, k.shift, h.shift, Prod.mk.eta]

end PseudoOnStrip
end Niu
