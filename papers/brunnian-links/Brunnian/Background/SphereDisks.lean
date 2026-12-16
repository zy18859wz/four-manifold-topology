module

public import Brunnian.Background.Disks
public import Brunnian.Units.SphereUnit

/-! # Full disks in the round four-sphere, allowing both ambient signs -/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function KnotUnits NormalChart Stereo
open scoped ContDiff

theorem NormalChart.mirror_sum (n : ℕ) (x : V) :
    squareSum 0 n (mirror x) = squareSum 0 n x := by
  unfold squareSum
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 0 <;> simp [mirror,hi]

theorem NormalChart.mirror_sphere (n : ℕ) : IsDiff mirror (sphere n) (sphere n) := by
  have h : MapsTo mirror (sphere n) (sphere n) := by
    intro x hx
    refine ⟨fun j hj => ?_,(mirror_sum _ _).trans hx.2⟩
    simp [mirror,show j ≠ 0 by omega,hx.1 j hj]
  have c : ContDiff ℝ ∞ mirror := by
    apply contDiff_pi.mpr
    intro i
    by_cases hi : i = 0 <;> simp [mirror,hi] <;> fun_prop
  exact ⟨⟨h,.of_contDiff c,mirror,fun x _ => mirror_sq x,.of_contDiff c⟩,
    fun x hx => ⟨mirror x,h hx,mirror_sq x⟩⟩

theorem NormalChart.mirror_ball (x : V) : mirror (ball 1 x) = ball 1 (mirror x) := by
  have h : Stereo.r (mirror x) = Stereo.r x := mirror_sum _ _
  funext i
  by_cases hi : i = 0
  · subst i
    simp [ball,pt,h,mirror]
  · have hv : i.val ≠ 0 := by omega
    simp only [ball,h]
    simp [mirror,pt,hi,hv]

theorem DiskSigns.to_round (D : DiskSigns) {b : V → V}
    (hb : IsEmb b (disk 4) (sphere 4)) :
    ∃ g, IsDiff g (sphere 4) (sphere 4) ∧ EqOn (g ∘ b) (ball 1) (disk 4) := by
  obtain ⟨H,h⟩ := D hb (ball_emb (s := 1) (by norm_num))
  rcases h with e|e
  · exact ⟨_,H.diff (empty_subset _),e⟩
  · refine ⟨_,(mirror_sphere 4).comp (H.diff (empty_subset _)),fun x hx => ?_⟩
    change mirror ((H.last ∘ b) x) = ball 1 x
    rw [e hx,comp_apply,mirror_ball,mirror_sq]

theorem DiskSigns.sphere_disks (D : DiskSigns) : SphereDisks := by
  refine ⟨manifold_disk (by decide) (by decide),?_⟩
  intro b c hb hc
  obtain ⟨f,hf,ef⟩ := D.to_round hb
  obtain ⟨g,hg,eg⟩ := D.to_round hc
  obtain ⟨k,hk,left,_⟩ := hg.inverse_exists
  refine ⟨_,hk.comp hf,fun x hx => ?_⟩
  change k ((f ∘ b) x) = c x
  rw [ef hx,← eg hx]
  exact left (hc.maps hx)

theorem standard_sphere_disks (D : Disks.Parametrized) : SphereDisks :=
  DiskSigns.sphere_disks (Disks.standard_signs D)

end Brunnian
