module

public import Brunnian.Disk.Change

/-!
# Regularity of height changes

Near the zero base vector one can work with the identity formula. All
angular expressions on the other chart have positive squared radii.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube.Bend

open Set Function Fibers

variable {R : ℝ} {q : Bend R}

section Continuous

variable {E : Type} [NormedAddCommGroup E] {A : Set E} {v : E → V} {t : E → ℝ}

theorem alter_local (hv : ContinuousOn v A) (a : ∀ x ∈ A, q.Allowed (v x) (t x))
    {x : E} (hx : x ∈ A) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      (EqOn (fun y => alter R (t y) (v y)) v (A ∩ U) ∨
      ∀ y ∈ A ∩ U, 0 < sndSq (v y)) := by
  by_cases p : 0 < sndSq (v x)
  · have c := second_sm.continuous.comp_continuousOn hv
    obtain ⟨U,hu,e⟩ := continuousOn_iff'.mp c (Ioi 0) isOpen_Ioi
    exact ⟨U,hu,(e.le ⟨p,hx⟩).1,Or.inr fun _ hy => (e.ge ⟨hy.2,hy.1⟩).1⟩
  have z : sndSq (v x) = 0 := le_antisymm (le_of_not_gt p) (second_nn _)
  have b := q.cut_lt.trans_le (gap_base (a x hx).1 z)
  have c := (sum_sm R).continuous.comp_continuousOn hv
  obtain ⟨U,hu,e⟩ := continuousOn_iff'.mp c (Ioi q.c) isOpen_Ioi
  refine ⟨U,hu,(e.le ⟨b,hx⟩).1,Or.inl fun y hy => ?_⟩
  have l : q.c < sumGap R (v y) := (e.ge ⟨hy.2,hy.1⟩).1
  change alter R (t y) (v y) = v y
  rw [(a y hy.1).fixed l.le,alter_same]

theorem alter_continuous (hv : ContinuousOn v A) (ht : ContinuousOn t A)
    (a : ∀ x ∈ A, q.Allowed (v x) (t x)) :
    ContinuousOn (fun x => alter R (t x) (v x)) A := by
  apply continuousOn_of_locally_continuousOn
  intro x hx
  obtain ⟨U,hu,hxU,k⟩ := alter_local hv a hx
  refine ⟨_,hu,hxU,?_⟩
  rcases k with e|p
  · exact (hv.mono inter_subset_left).congr e
  have h := (diff_sm R).continuous.comp_continuousOn hv
  have f : ContinuousOn (fun y => fstRadius R (diffGap R (v y)) (t y)) A :=
    continuousOn_const.add ((ht.add h).div_const 2)
  have g : ContinuousOn (fun y => sndRadius (diffGap R (v y)) (t y)) A :=
    continuousOn_const.sub ((ht.sub h).div_const 2)
  exact (radii_ct (f.mono inter_subset_left) (g.mono inter_subset_left)
    (hv.mono inter_subset_left) (fun _ hy => q.first_pos (a _ hy.1).1) p).congr
      (fun _ hy => (a _ hy.1).formula (p _ hy))

end Continuous

variable {A : Region} {t : V → ℝ}

theorem alter_smooth (ht : SmoothOn t A) (a : ∀ z ∈ A, q.Allowed z (t z)) :
    SmoothOn (fun z => alter R (t z) z) A := by
  apply SmoothOn.of_local
  intro x hx
  obtain ⟨U,hu,hxU,k⟩ := alter_local (v := id) continuousOn_id a hx
  refine ⟨_,hu,hxU,?_⟩
  rcases k with e|p
  · exact (SmoothOn.id _).congr e
  have h := SmoothOn.of_contDiff (s := A) (diff_sm R)
  have f : SmoothOn (fun z => fstRadius R (diffGap R z) (t z)) A :=
    (SmoothOn.const R).add ((ht.add h).div (.const 2) (fun _ _ => by norm_num))
  have g : SmoothOn (fun z => sndRadius (diffGap R z) (t z)) A :=
    (SmoothOn.const 1).sub ((ht.sub h).div (.const 2) (fun _ _ => by norm_num))
  exact (radii_sm (f.mono inter_subset_left) (g.mono inter_subset_left)
    (SmoothOn.id _) (fun _ hy => (a _ hy.1).bounds.1)
    (fun _ hy => (a _ hy.1).bounds.2.2.2.2 (p _ hy))
    (fun _ hy => q.first_pos (a _ hy.1).1) p).congr
      (fun _ hy => (a _ hy.1).formula (p _ hy))

end Brunnian.Relative.Tube.Bend
