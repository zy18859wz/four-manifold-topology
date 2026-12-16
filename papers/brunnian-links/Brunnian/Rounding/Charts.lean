module

public import Brunnian.Rounding.Continued

/-! # Exact wedge equations for the region and the marked edge -/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend

open Set Function Relative.Fibers

variable {N A E K : Region} {b c h : V → V} {s : ℝ}

theorem open_subset (hs : s^2 = 1) : panel s '' openDisk ⊆ bar :=
  (image_mono (show openDisk ⊆ disk 2 from fun _ h => h.1)).trans (panel_subset hs)

theorem end_wedge (m : Diffeomorphic (sphere 3) N) (hs : s^2 = 1)
    (a : EndFace N b h s) (ck : IsClosed K) (dk : Disjoint (b '' disk 3) K)
    (r : ∀ x ∉ K, x ∈ A ↔ x ∈ h '' bar ∨ x ∈ b '' disk 3)
    (e : ∀ x ∉ K, x ∈ E ↔
      x ∈ b '' sphere 2 \ (h ∘ panel s) '' openDisk ∨ x ∈ h '' lateral) :
    Nonempty (Wedge N A E h s) := by
  obtain ⟨g⟩ := continuation m hs a
  obtain ⟨U,W,hu,hw,o,p,d,k⟩ := g.avoid hs a ck dk
  refine ⟨⟨hs,_,_,_,hu,hw,d,p,fun _ q => g.agrees ⟨panel_subset hs q,g.panel_in q⟩,
    ?_,?_⟩⟩
  · intro z hz
    have v : z ∈ plane 3 ∩ g.O := ⟨hz.1,o hz.2⟩
    obtain ⟨n,q⟩ := k _ hz
    rw [r _ n,q bar Subset.rfl,bar_iff,and_iff_right hz.1,signed_interval hs,
      and_iff_right (g.lower z v).le,g.ball z v,hull_test]
    exact ⟨fun a => a.imp And.left id,by
      rintro (u|u)
      · exact (le_total (s*z 2) 1).imp (fun t => ⟨u,t⟩) id
      exact Or.inr u⟩
  · intro z hz
    have v : z ∈ plane 3 ∩ g.O := ⟨hz.1,o hz.2⟩
    obtain ⟨n,q⟩ := k _ hz
    rw [e _ n,Set.mem_sdiff,image_comp,q _ (open_subset hs),q _ lateral_sub,
      g.sphere z v,panel_open,lateral_iff,and_iff_right hz.1,and_iff_right hz.1,
      signed_interval hs,and_iff_right (g.lower z v).le,← signed_eq hs,boundary_test]
    exact or_congr (show (s*z 2 = 1 ∧ ¬(fstSq z < 1 ∧ s*z 2 = 1)) ↔
      1 ≤ fstSq z ∧ s*z 2 = 1 from
      ⟨fun a => ⟨le_of_not_gt fun t => a.2 ⟨t,a.1⟩,a.1⟩,
        fun a => ⟨a.2,fun t => a.1.not_gt t.1⟩⟩) Iff.rfl

theorem closed_ball (a : IsEmb b (disk 3) N) : IsClosed (b '' disk 3) :=
  ((compact_disk 3).image_of_continuousOn a.smooth.continuousOn).isClosed

theorem closed_bridge (a : IsEmb h bar N) : IsClosed (h '' bar) :=
  (compact_bar.image_of_continuousOn a.smooth.continuousOn).isClosed

theorem no_face {x : V} (h : x ∉ b '' disk 3) : x ∉ b '' sphere 2 :=
  fun e => h (image_mono (sphere_disk_subset 2) e)

theorem front_wedge (m : Diffeomorphic (sphere 3) N) (a : Attachment N b c h) :
    Nonempty (Wedge N (hull b c h) (boundary b c h) h 1) := by
  refine end_wedge m (by norm_num) a.front (closed_ball a.back.ball) a.apart ?_ ?_
  · intro x k
    exact or_iff_left k
  · intro x k
    exact or_congr (or_iff_left fun u => no_face k u.1) Iff.rfl

theorem back_wedge (m : Diffeomorphic (sphere 3) N) (a : Attachment N b c h) :
    Nonempty (Wedge N (hull b c h) (boundary b c h) h (-1)) := by
  refine end_wedge m (by norm_num) a.back (closed_ball a.front.ball) a.apart.symm ?_ ?_
  · intro x k
    exact or_congr (or_iff_left k) Iff.rfl
  · intro x k
    exact or_congr (or_iff_right fun u => no_face k u.1) Iff.rfl

end Brunnian.Bing.Bend
