module

public import Brunnian.Bouquet.Strips

/-!
# The radial deformation in the orbit half-plane

On a fixed strip the radial coordinates are horizontal displacement
from its component and distance from unit radius. Each actual wall
contributes a linear form and so does the floor. An outward ray meeting
none of these faces will end at the point at infinity.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Function

variable {n m : ℕ} {i : Fin m} {p : Space n} {t : unitInterval}

def gauge (i : Fin m) (p : Space n) : ℝ :=
  max (max 0 (1 - ‖p.2‖))
    (max (if 0 < i.val then center i - p.1 else 0)
      (if i.val + 1 < m then p.1 - center i else 0))

def factor (i : Fin m) (t : unitInterval) (p : Space n) : ℝ :=
  min 1 (max (1-t.val) (gauge i p))

theorem gauge_continuous (i : Fin m) : Continuous (gauge (n := n) i) := by
  unfold gauge
  split_ifs <;> fun_prop

theorem factor_continuous (i : Fin m) :
    Continuous (fun z : unitInterval × Space n => factor i z.1 z.2) := by
  unfold factor
  exact continuous_const.min ((continuous_const.sub
    (continuous_subtype_val.comp continuous_fst)).max ((gauge_continuous i).comp continuous_snd))

theorem gauge_le {r : ℝ} :
    gauge i p ≤ r ↔
      (0 ≤ r ∧ 1 - ‖p.2‖ ≤ r) ∧
      (0 < i.val → center i - p.1 ≤ r) ∧ (i.val + 1 < m → p.1 - center i ≤ r) := by
  unfold gauge
  simp only [max_le_iff]
  split_ifs <;> tauto

theorem gauge_nonneg (i : Fin m) (p : Space n) : 0 ≤ gauge i p :=
  (gauge_le.mp (le_refl _)).1.1

theorem gauge_bound (h : p.1 ∈ band i) : gauge i p ≤ 1 :=
  gauge_le.mpr ⟨⟨zero_le_one,sub_le_self _ (norm_nonneg _)⟩,h⟩

theorem gauge_eq (h : p.1 ∈ band i) :
    gauge i p = 1 ↔ p.2 = 0 ∨ wall m p.1 := by
  have b := gauge_bound (p := p) h
  constructor
  · intro e
    have k : gauge i p < 1 ↔ (0 < ‖p.2‖) ∧
        (0 < i.val → center i - p.1 < 1) ∧
        (i.val + 1 < m → p.1 - center i < 1) := by
      unfold gauge
      simp only [max_lt_iff,zero_lt_one,true_and,sub_lt_self_iff]
      split_ifs <;> simp_all only [zero_lt_one, true_implies, false_implies, true_and, and_true]
    by_contra bad
    have e' : ¬ edge i p.1 := fun a => bad (Or.inr (edge_wall a))
    have v : gauge i p < 1 := k.mpr ⟨norm_pos_iff.mpr fun z => bad (.inl z),
      fun a => lt_of_le_of_ne (h.1 a) (fun u => e' (.inl ⟨a,u⟩)),
      fun a => lt_of_le_of_ne (h.2 a) (fun u => e' (.inr ⟨a,u⟩))⟩
    exact v.ne e
  · intro k
    apply le_antisymm b
    have q := gauge_le.mp (le_refl (gauge i p))
    rcases k with u|w
    · simpa [u] using q.1.2
    rcases wall_edge h w with ⟨l,hl⟩|⟨r,hr⟩
    · exact hl ▸ q.2.1 l
    · exact hr ▸ q.2.2 r

theorem factor_nonneg (i : Fin m) (t : unitInterval) (p : Space n) :
    0 ≤ factor i t p :=
  le_min zero_le_one ((gauge_nonneg i p).trans (le_max_right _ _))

theorem factor_bound (i : Fin m) (t : unitInterval) (p : Space n) :
    factor i t p ≤ 1 := min_le_left _ _

theorem gauge_factor (h : p.1 ∈ band i) (t : unitInterval) :
    gauge i p ≤ factor i t p :=
  le_min (gauge_bound h) (le_max_right _ _)

@[simp] theorem factor_start (i : Fin m) (p : Space n) : factor i 0 p = 1 := by
  apply le_antisymm (factor_bound ..)
  exact le_min le_rfl ((show 1 ≤ 1 - (0 : unitInterval).val by simp).trans (le_max_left _ _))

theorem factor_end (h : p.1 ∈ band i) : factor i 1 p = gauge i p := by
  rw [factor,show (1 : unitInterval).val = 1 from rfl,sub_self,max_eq_right (gauge_nonneg i p)]
  exact min_eq_right (gauge_bound h)

theorem factor_fixed (h : p.1 ∈ band i) (b : p.2 = 0 ∨ wall m p.1)
    (t : unitInterval) : factor i t p = 1 :=
  le_antisymm (factor_bound ..) (((gauge_eq h).mpr b).ge.trans (gauge_factor h t))

end Brunnian.Bouquet
