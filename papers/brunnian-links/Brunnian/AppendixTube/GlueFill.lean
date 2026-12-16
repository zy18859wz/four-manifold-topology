module

public import Brunnian.AppendixTube.GluePolar

/-!
# Extending a prescribed boundary homotopy over a solid tube

Each filling has a single zero locus, namely the core in its own
coordinate. Its value stays on one coordinate axis at every point.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube.Polar
open Set Function Topology Appendix Bouquet EdgeCover unitInterval

variable {n m : ℕ} {g : C(S n × Circle,Rose m)} {i : Fin m}
    (H : g.Homotopy ((Wedge.loop () i).comp ContinuousMap.snd))

open scoped Classical in
def fill (p : S n × Disk) : Fin m → ℂ :=
  if h : p ∈ shell n then values m (H (stage n ⟨p,h⟩))
  else branch i (2*p.2.val)

theorem fill_shell (p : S n × Disk) (h : p ∈ shell n) :
    fill H p = values m (H (stage n ⟨p,h⟩)) := by
  unfold fill
  split <;> rfl

theorem fill_small (p : S n × Disk) (h : ‖p.2.val‖ ≤ 1/2) :
    fill H p = branch i (2*p.2.val) := by
  by_cases a : p ∈ shell n
  · obtain ⟨u,v⟩ := stage_half ⟨p,a⟩ (le_antisymm h a)
    rw [fill_shell H p a]
    change values m (H (time ⟨p,a⟩,p.1,angle ⟨p,a⟩)) = _
    rw [u,H.apply_one,ContinuousMap.comp_apply,ContinuousMap.snd_apply,values_loop,v]
  unfold fill
  split <;> first | rfl | contradiction

theorem fill_rim (u : S n) (c : Circle) :
    fill H (u,onRim c) = values m (g (u,c)) := by
  have h : (u,onRim c) ∈ shell n := by
    change (1/2:ℝ) ≤ ‖c.val‖
    rw [Circle.norm_coe]
    norm_num
  rw [fill_shell H _ h,stage_outer,H.apply_zero]

theorem fill_continuous : Continuous (fill H) := by
  let A := {p : S n × Disk | ‖p.2.val‖ ≤ 1/2}
  have l : ContinuousOn (fill H) A := by
    have b : Continuous (fun p : S n × Disk => branch i (2*p.2.val)) := by
      apply continuous_pi
      intro j
      unfold branch
      split_ifs <;> fun_prop
    exact b.continuousOn.congr (fun p h => fill_small H p h)
  have r : ContinuousOn (fill H) (shell n) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (shell n).domRestrict (fill H) = values m ∘ H ∘ stage n :=
      funext fun p => fill_shell H p.val p.property
    rw [e]
    exact (values m).continuous.comp (H.continuous.comp (stage n).continuous)
  have a : IsClosed A := isClosed_le continuous_snd.subtype_val.norm continuous_const
  have b : IsClosed (shell n) := isClosed_le continuous_const continuous_snd.subtype_val.norm
  have c : A ∪ shell n = univ := eq_univ_of_forall fun p => le_total ‖p.2.val‖ (1/2)
  exact continuousOn_univ.mp (c ▸ l.union_of_isClosed r a b)

def filling : C(S n × Disk,Fin m → ℂ) := ⟨fill H,fill_continuous H⟩

theorem fill_sparse (p : S n × Disk) : Sparse (fill H p) := by
  rcases le_total ‖p.2.val‖ (1/2) with h|h
  · rw [fill_small H p h]
    exact branch_sparse _ _
  rw [fill_shell H p h]
  exact values_sparse _

theorem fill_zero (p : S n × Disk) (j : Fin m) :
    fill H p j = 0 ↔ j = i ∧ p.2.val = 0 := by
  rcases le_total ‖p.2.val‖ (1/2) with h|h
  · rw [fill_small H p h]
    by_cases e : j = i
    · subst j
      simp
    simp [branch,e]
  rw [fill_shell H p h]
  have b := norm_pos_iff.mp (shell_pos (n := n) ⟨p,h⟩)
  exact iff_of_false (values_ne _ _) (fun e => b e.2)

end Brunnian.AppendixTube.Polar
