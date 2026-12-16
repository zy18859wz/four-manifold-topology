module

public import Brunnian.Disk.Height

/-!
# Lifting height changes to the two angular disk factors
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube

open Set Function Fibers

def alter (R t : ℝ) (z : V) :=
  if t = sumGap R z then z
  else radii (fstRadius R (diffGap R z) t) (sndRadius (diffGap R z) t) z

theorem alter_same (R : ℝ) (z : V) : alter R (sumGap R z) z = z := by simp [alter]

namespace Bend

variable {R v t : ℝ} {z : V} {q : Bend R}

def Allowed (q : Bend R) (z : V) (t : ℝ) :=
  z ∈ sharp R ∧ (t = sumGap R z ∨
    (sumGap R z < q.c ∧ t < q.c ∧ |diffGap R z| ≤ t))

namespace Allowed

theorem fixed (h : q.Allowed z t) (hc : q.c ≤ sumGap R z) : t = sumGap R z :=
  h.2.resolve_right (fun a => a.1.not_ge hc)

theorem bounds (h : q.Allowed z t) :
    0 < fstRadius R (diffGap R z) t ∧ fstRadius R (diffGap R z) t ≤ 1 ∧
    R ≤ fstRadius R (diffGap R z) t ∧ sndRadius (diffGap R z) t ≤ 1 ∧
    (0 < sndSq z → 0 < sndRadius (diffGap R z) t) := by
  rcases h.2 with a|⟨_,s,p⟩
  · rw [a,recover_first,recover_second]
    obtain ⟨_,k,l⟩ := block_iff.mp h.1.1
    exact ⟨q.first_pos h.1,k,h.1.2,l,id⟩
  obtain ⟨b,d⟩ := abs_le.mp p
  unfold fstRadius sndRadius
  exact ⟨by linarith [q.pos],by linarith [q.small],by linarith,by linarith,
    fun _ => by linarith [q.cut_lt]⟩

theorem formula (h : q.Allowed z t) (p : 0 < sndSq z) :
    alter R t z = radii (fstRadius R (diffGap R z) t) (sndRadius (diffGap R z) t) z := by
  unfold alter
  split
  next e => rw [e,recover_first,recover_second,radii_one h.1.1.1 (q.first_pos h.1) p]
  next => rfl

theorem radii_eq (h : q.Allowed z t) :
    alter R t z ∈ plane 4 ∧
    fstSq (alter R t z) = fstRadius R (diffGap R z) t ∧
    sndSq (alter R t z) = sndRadius (diffGap R z) t := by
  rcases h.2 with a|b
  · rw [a,alter_same,recover_first,recover_second]
    exact ⟨h.1.1.1,rfl,rfl⟩
  have p := q.base_pos h.1 b.1.le
  rw [h.formula p]
  exact ⟨radii_plane _ _ _,first_radii _ h.bounds.1 (q.first_pos h.1),
    second_radii _ (h.bounds.2.2.2.2 p) p⟩

theorem sharp_mem (h : q.Allowed z t) : alter R t z ∈ sharp R := by
  obtain ⟨a,b,c⟩ := h.radii_eq
  obtain ⟨_,d,e,f,_⟩ := h.bounds
  exact ⟨block_iff.mpr ⟨a,b.le.trans d,c.le.trans f⟩,e.trans_eq b.symm⟩

theorem diff (h : q.Allowed z t) : diffGap R (alter R t z) = diffGap R z :=
  recover_diff h.radii_eq.2.1 h.radii_eq.2.2

theorem sum (h : q.Allowed z t) : sumGap R (alter R t z) = t :=
  recover_sum h.radii_eq.2.1 h.radii_eq.2.2

theorem reverse (h : q.Allowed z t) : q.Allowed (alter R t z) (sumGap R z) := by
  refine ⟨h.sharp_mem,?_⟩
  rw [h.diff,h.sum]
  exact h.2.imp Eq.symm fun a => ⟨a.2.1,a.1,quadrant_of_sharp h.1⟩

theorem cancel (h : q.Allowed z t) : alter R (sumGap R z) (alter R t z) = z := by
  rcases h.2 with a|b
  · rw [a,alter_same,alter_same]
  have p := q.base_pos h.1 b.1.le
  have l := h.bounds.2.2.2.2 p
  have k : 0 < sndSq (alter R t z) := l.trans_eq h.radii_eq.2.2.symm
  rw [h.reverse.formula k,h.diff,recover_first,recover_second,h.formula p]
  exact radii_cancel h.1.1.1 h.bounds.1 l (q.first_pos h.1) p

end Allowed

theorem forward (q : Bend R) (hz : z ∈ sharp R) :
    q.Allowed z (q.up (sumGap R z)) := by
  refine ⟨hz,?_⟩
  by_cases h : q.c ≤ sumGap R z
  · exact Or.inl (q.same h)
  have b := lt_of_not_ge h
  exact Or.inr ⟨b,q.up_small (gap_nonneg hz) b,
    (quadrant_of_sharp hz).trans ((le_abs_self _).trans (q.extensive _))⟩

theorem backward (q : Bend R) (hz : z ∈ q.rounded) :
    q.Allowed z (q.down (sumGap R z)) := by
  refine ⟨hz.1,?_⟩
  by_cases h : q.c ≤ sumGap R z
  · exact Or.inl ((congrArg q.down (q.same h).symm).trans (q.cancel_up (gap_nonneg hz.1)))
  have b := lt_of_not_ge h
  exact Or.inr ⟨b,(q.down_le (q.min_gap hz)).trans_lt b,q.down_ge hz.2⟩

end Bend
end Brunnian.Relative.Tube
