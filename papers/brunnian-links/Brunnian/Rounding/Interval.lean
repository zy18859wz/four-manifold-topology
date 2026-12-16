module

public import Brunnian.Disk.Profile

/-!
# A supported change of breakpoint

The piecewise affine homeomorphism of the real line fixes both endpoints
of [−d,d], takes l to r and is the identity outside. A min–max formula
gives continuity with the breakpoints varying.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend

open Set Function

def tent (d l y : ℝ) := max 0 (min ((d+y)/(d+l)) ((d-y)/(d-l)))
def send (d l r y : ℝ) := y + (r-l) * tent d l y

theorem send_refl (d l y : ℝ) : send d l l y = y := by simp [send]

variable {d l r y : ℝ}

theorem send_continuous {E : Type} [TopologicalSpace E] {A : Set E} {l r y : E → ℝ}
    (a : ContinuousOn l A) (b : ContinuousOn r A) (c : ContinuousOn y A)
    (h : ∀ x ∈ A, l x ∈ Ico 0 d) : ContinuousOn (fun x => send d (l x) (r x) (y x)) A := by
  have pos (x) (hx : x ∈ A) : d+l x ≠ 0 := by
    obtain ⟨p,q⟩ := h x hx
    linarith
  have neg (x) (hx : x ∈ A) : d-l x ≠ 0 := (sub_pos.mpr (h x hx).2).ne'
  exact c.add ((b.sub a).mul (continuousOn_const.sup
    (((continuousOn_const.add c).div (continuousOn_const.add a) pos).inf
      ((continuousOn_const.sub c).div (continuousOn_const.sub a) neg))))

theorem send_fixed (hl : l ∈ Ico 0 d) (hy : d ≤ |y|) : send d l r y = y := by
  have t : min ((d+y)/(d+l)) ((d-y)/(d-l)) ≤ 0 := by
    rcases le_abs.mp hy with a|a
    · exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (sub_nonneg.mpr hl.2.le))
    · exact min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith [hl.1,hl.2]))
  rw [send,tent,max_eq_left t,mul_zero,add_zero]

theorem send_left (hl : l ∈ Ico 0 d) (low : -d ≤ y) (high : y ≤ l) :
    send d l r y = -d + (d+y) * (d+r) / (d+l) := by
  have a : 0 < d+l := by linarith [hl.1,hl.2]
  have b : 0 < d-l := sub_pos.mpr hl.2
  have c : (d+y)/(d+l) ≤ (d-y)/(d-l) := by
    rw [div_le_div_iff₀ a b]
    nlinarith [mul_le_mul_of_nonneg_left high (hl.1.trans hl.2.le)]
  rw [send,tent,min_eq_left c,max_eq_right (div_nonneg (by linarith) a.le)]
  field_simp
  ring

theorem send_right (hl : l ∈ Ico 0 d) (low : l ≤ y) (high : y ≤ d) :
    send d l r y = d - (d-y) * (d-r) / (d-l) := by
  have a : 0 < d+l := by linarith [hl.1,hl.2]
  have b : 0 < d-l := sub_pos.mpr hl.2
  have c : (d-y)/(d-l) ≤ (d+y)/(d+l) := by
    rw [div_le_div_iff₀ b a]
    nlinarith [mul_le_mul_of_nonneg_left low (hl.1.trans hl.2.le)]
  rw [send,tent,min_eq_right c,max_eq_right (div_nonneg (by linarith) b.le)]
  field_simp
  ring

theorem send_center (hl : l ∈ Ico 0 d) (r : ℝ) : send d l r l = r := by
  rw [send_left hl (by linarith [hl.1,hl.2]) le_rfl]
  have a : 0 < d+l := by linarith [hl.1,hl.2]
  field_simp
  ring

theorem send_below (hl : l ∈ Ico 0 d) (hr : r ∈ Ico 0 d) (a : -d ≤ y) (b : y ≤ l) :
    -d ≤ send d l r y ∧ send d l r y ≤ r := by
  rw [send_left hl a b]
  have p : 0 < d+l := by linarith [hl.1,hl.2]
  have q : 0 < d+r := by linarith [hr.1,hr.2]
  refine ⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg (by linarith) q.le) p.le),?_⟩
  have c := (div_le_iff₀ p).mpr (show (d+y)*(d+r) ≤ (d+r)*(d+l) by
    nlinarith [mul_le_mul_of_nonneg_right b q.le])
  linarith

theorem send_above (hl : l ∈ Ico 0 d) (hr : r ∈ Ico 0 d) (a : l ≤ y) (b : y ≤ d) :
    r ≤ send d l r y ∧ send d l r y ≤ d := by
  rw [send_right hl a b]
  have p : 0 < d-l := sub_pos.mpr hl.2
  have q : 0 < d-r := sub_pos.mpr hr.2
  refine ⟨?_,sub_le_self _ (div_nonneg (mul_nonneg (by linarith) q.le) p.le)⟩
  have c := (div_le_iff₀ p).mpr (show (d-y)*(d-r) ≤ (d-r)*(d-l) by
    nlinarith [mul_le_mul_of_nonneg_right a q.le])
  linarith

theorem send_inverse (hl : l ∈ Ico 0 d) (hr : r ∈ Ico 0 d) (y : ℝ) :
    send d r l (send d l r y) = y := by
  by_cases h : d ≤ |y|
  · rw [send_fixed hl h,send_fixed hr h]
  obtain ⟨a,b⟩ := abs_lt.mp (lt_of_not_ge h)
  rcases le_total y l with e|e
  · obtain ⟨m,n⟩ := send_below hl hr a.le e
    rw [send_left hr m n,send_left hl a.le e]
    have p : 0 < d+l := by linarith [hl.1,hl.2]
    have q : 0 < d+r := by linarith [hr.1,hr.2]
    field_simp
    ring
  obtain ⟨m,n⟩ := send_above hl hr e b.le
  rw [send_right hr m n,send_right hl e b.le]
  have p : 0 < d-l := sub_pos.mpr hl.2
  have q : 0 < d-r := sub_pos.mpr hr.2
  field_simp
  ring

theorem send_eq (hl : l ∈ Ico 0 d) (hr : r ∈ Ico 0 d) : send d l r y = r ↔ y = l := by
  refine ⟨fun e => ?_,fun e => e.symm ▸ send_center hl r⟩
  rw [← send_inverse hl hr y,e,send_center hr]

theorem send_le (hl : l ∈ Ico 0 d) (hr : r ∈ Ico 0 d) : send d l r y ≤ r ↔ y ≤ l := by
  by_cases h : d ≤ |y|
  · rw [send_fixed hl h]
    rcases le_abs.mp h with a|a
    · exact iff_of_false (by linarith [hr.2]) (by linarith [hl.2])
    · exact iff_of_true (by linarith [hr.1,hr.2]) (by linarith [hl.1,hl.2])
  obtain ⟨a,b⟩ := abs_lt.mp (lt_of_not_ge h)
  refine ⟨fun e => ?_,fun e => (send_below hl hr a.le e).2⟩
  rcases le_total y l with g|g
  · exact g
  exact ((send_eq hl hr).mp (le_antisymm e (send_above hl hr g b.le).1)).le

theorem send_range (hl : l ∈ Ico 0 d) (hr : r ∈ Ico 0 d) (h : |y| ≤ d) :
    |send d l r y| ≤ d := by
  obtain ⟨a,b⟩ := abs_le.mp h
  rcases le_total y l with e|e
  · obtain ⟨p,q⟩ := send_below hl hr a e
    exact abs_le.mpr ⟨p,q.trans hr.2.le⟩
  obtain ⟨p,q⟩ := send_above hl hr e b
  exact abs_le.mpr ⟨by linarith [hr.1,hr.2],q⟩

end Brunnian.Bing.Bend
