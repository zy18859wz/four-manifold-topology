module

public import Formal.LocalCollars
public import Formal.Barbells

@[expose] public section
noncomputable section
open Set ContDiff

namespace Niu

namespace Bottom

variable {Q : VCylMap}

/-- Extend spatially by identity and prolong by constant tracks in time. -/
def prolong (b : Bottom Q) (q : StripCyl) : StripCyl :=
  let t := (projIcc 0 1 zero_le_one q.1).val
  b.coords (t,q.2) + (q.1-t,0)

theorem prolong_slab (b : Bottom Q) (q : StripCyl) (ht : q.1 ∈ Icc (0:ℝ) 1) :
    b.prolong q = b.coords q := by
  simp [prolong,projIcc_of_mem zero_le_one ht]

theorem prolong_inc (b : Bottom Q) (q : WCyl) :
    b.prolong (cylInc q) = cylInc (b.lift q) :=
  (b.prolong_slab _ q.1.property).trans (b.coords_inc q)

theorem prolong_out (b : Bottom Q) (t : ℝ) (z : Strip) (hz : 1 < ‖z.2‖) :
    b.prolong (t,z) = (t,z) := by
  have ho (s : ℝ) : (s,z) ∉ solidCyl := fun h => hz.not_ge h.2
  simp [prolong,coords,ho]

theorem prolong_bot (b : Bottom Q) (t : ℝ) (ht : t ≤ 0) (z : Strip) :
    b.prolong (t,z) = (t,z) := by
  by_cases hz : ‖z.2‖ ≤ 1
  · have hh : b.coords (0,z) = (0,z) :=
      (b.coords_inc (0,asW z hz)).trans (congrArg cylInc (b.zero _))
    simp [prolong,projIcc_of_le_left zero_le_one ht,hh]
  · exact b.prolong_out _ _ (lt_of_not_ge hz)

theorem prolong_shift (b : Bottom Q) (n : ℤ) (t : ℝ) (z : Strip) :
    b.prolong (t,shift n z) = ((b.prolong (t,z)).1,shift n (b.prolong (t,z)).2) := by
  by_cases hz : ‖z.2‖ ≤ 1
  · let w := asW z hz
    let s := projIcc (0:ℝ) 1 zero_le_one t
    have h₁ : b.coords (s.val,z) = cylInc (b.lift (s,w)) := b.coords_inc (s,w)
    have h₂ : b.coords (s.val,shift n z) =
        cylInc (b.lift (s,translateW n w)) := b.coords_inc (s,translateW n w)
    unfold prolong
    dsimp only
    rw [h₁,h₂,b.translate]
    simp [cylInc,translateW,shift,inc]
  · rw [b.prolong_out _ _ (show 1 < ‖(shift n z).2‖ from lt_of_not_ge hz),
      b.prolong_out _ _ (lt_of_not_ge hz)]

theorem prolong_collar (b : Bottom Q) (h : SideCollar Q) :
    ∃ r : ℝ, r < 1 ∧ ∀ (t : ℝ) (z : Strip), r ≤ ‖z.2‖ → b.prolong (t,z) = (t,z) := by
  obtain ⟨r,hr,hfix⟩ := h
  refine ⟨r,hr,?_⟩
  intro t z hz
  by_cases hu : ‖z.2‖ ≤ 1
  · let w := asW z hu
    have hh (s : unitInterval) : b.coords (s.val,z) = (s.val,z) :=
      (b.coords_inc (s,w)).trans (congrArg cylInc (b.fixed s w (fun u => hfix u _ hz)))
    unfold prolong
    dsimp only
    rw [hh]
    simp
  · exact b.prolong_out _ _ (lt_of_not_ge hu)

end Bottom

namespace TubePseudo

variable {f : RS} {Q : VCylMap}

theorem prolong_top (h : TubePseudo f Q) (t : ℝ) (ht : 1 ≤ t) (z : Strip) :
    h.bot.prolong (t,z) = (t,preferred f.val z) := by
  by_cases hz : ‖z.2‖ ≤ 1
  · let w := asW z hz
    have hh : h.bot.coords (1,z) = (1,preferred f.val z) := by
      change h.bot.coords (cylInc (1,w)) = (1,preferred f.val (inc w))
      rw [h.bot.coords_inc,h.bot.terminal f.val h.top (fun u => h.side u _ (wall_eq _)),
        preferred_inc]
      rfl
    simp [Bottom.prolong,projIcc_of_right_le zero_le_one ht,hh]
  · rw [h.bot.prolong_out _ _ (lt_of_not_ge hz),preferred_exterior _ _ (le_of_not_ge hz)]

theorem prolong_smooth (h : TubePseudo f Q) (hc : SideCollar Q) :
    ContDiffOn ℝ ∞ h.bot.prolong (Icc 0 1 ×ˢ univ) := by
  obtain ⟨r,hr,k⟩ := h.bot.prolong_collar hc
  exact collar_glue (h.smooth.congr (fun q hq => h.bot.prolong_slab q hq.1))
    contDiff_id hr (fun t _ => k t)

theorem prolong_cont (h : TubePseudo f Q) (hc : SideCollar Q) :
    Continuous h.bot.prolong := by
  let p := fun q : StripCyl => ((projIcc (0:ℝ) 1 zero_le_one q.1).val,q.2)
  have hp : Continuous p := by unfold p; fun_prop
  have hh := (h.prolong_smooth hc).continuousOn.comp_continuous hp
    (fun q => ⟨(projIcc (0:ℝ) 1 zero_le_one q.1).property,mem_univ _⟩)
  have he : Continuous (h.bot.coords ∘ p) := hh.congr
    (fun q => h.bot.prolong_slab _ (projIcc (0:ℝ) 1 zero_le_one q.1).property)
  exact he.add ((continuous_fst.sub hp.fst).prodMk continuous_const)

theorem prolong_undo (h : TubePseudo f Q) (q : StripCyl) :
    h.symm.bot.prolong (h.bot.prolong q) = q := by
  rcases q with ⟨t,z⟩
  rcases lt_or_ge t 0 with ht|ht
  · rw [h.bot.prolong_bot _ ht.le,h.symm.bot.prolong_bot _ ht.le]
  rcases lt_or_ge 1 t with hu|hu
  · rw [h.prolong_top _ hu.le, h.symm.prolong_top _ hu.le]
    change (t,preferred (f.val⁻¹) (preferred f.val z)) = _
    rw [map_inv,Homeomorph.inv_apply,Homeomorph.symm_apply_apply]
  by_cases hz : ‖z.2‖ ≤ 1
  · let a : WCyl := (⟨t,ht,hu⟩,asW z hz)
    change h.bot.symm.prolong (h.bot.prolong (cylInc a)) = cylInc a
    rw [Bottom.prolong_inc,Bottom.prolong_inc,Bottom.undo]
  · rw [h.bot.prolong_out _ _ (lt_of_not_ge hz),h.symm.bot.prolong_out _ _ (lt_of_not_ge hz)]

theorem toStrip (h : TubePseudo f Q) (hc : SideCollar Q) :
    ∃ P : CylMap, StripPseudo f P := by
  let P : CylMap :=
    { toFun := h.bot.prolong
      invFun := h.symm.bot.prolong
      left_inv := h.prolong_undo
      right_inv := h.symm.prolong_undo
      continuous_toFun := h.prolong_cont hc
      continuous_invFun := h.symm.prolong_cont hc.symm }
  exact ⟨P,h.prolong_smooth hc,h.symm.prolong_smooth hc.symm,
    h.bot.prolong_bot,h.prolong_top,h.bot.prolong_collar hc,h.bot.prolong_shift⟩

end TubePseudo

def pseudoSubgroup : Subgroup RS where
  carrier := {f | ∃ P : CylMap, StripPseudo f P}
  one_mem' := by
    refine ⟨1,?_⟩
    change PseudoOnStrip (preferred 1) 1
    rw [map_one]
    exact PseudoOnStrip.one
  mul_mem' := by
    rintro f g ⟨P,h⟩ ⟨Q,k⟩
    refine ⟨P*Q,?_⟩
    change PseudoOnStrip (preferred (f.val*g.val)) _
    rw [map_mul]
    exact PseudoOnStrip.mul h k
  inv_mem' := by
    rintro f ⟨P,h⟩
    exact ⟨P.symm,StripPseudo.symm h⟩

/-- Products and inverses of actual cylinders use the same group order
as the word of top maps. -/
theorem pseudo_word {δ : ℕ → RS} (h : E6 δ) (a : A) :
    ∃ P, StripPseudo (word δ a) P := by
  apply word_mem pseudoSubgroup (δ := δ) _ a
  intro n
  obtain ⟨Q,hQ,hc⟩ := h n
  exact hQ.toStrip hc

end Niu
