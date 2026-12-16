module

public import Brunnian.Rounding.Charts

/-! # Regularity of the joined region off the two attaching circles -/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend

open Set Function Filter Topology Relative.Fibers

variable {N A E B T C : Region} {b c h : V → V} {x : V} {s : ℝ}

theorem unique_piece (cc : IsClosed C) (sa : A ⊆ B ∪ C) (sb : B ⊆ A)
    (e : x ∈ E ↔ x ∈ T) (hx : x ∈ B) (xc : x ∉ C) (r : Regular B T x) :
    Regular A E x := by
  refine r.local hx ?_ e
  filter_upwards [cc.isOpen_compl.mem_nhds xc] with y hy
  exact ⟨fun k => (sa k).resolve_right hy,fun k => sb k⟩

theorem disk_only (a : IsEmb b (disk 3) N) (hb : x ∈ b '' disk 3)
    (hh : x ∉ h '' bar) (hc : x ∉ c '' disk 3)
    (cc : IsClosed (c '' disk 3)) (ch : IsClosed (h '' bar))
    (hs : s^2 = 1)
    (r : A = h '' bar ∪ b '' disk 3 ∪ c '' disk 3)
    (e : E = (b '' sphere 2 \ (h ∘ panel s) '' openDisk) ∪ T ∪ h '' lateral)
    (t : T ⊆ c '' sphere 2) : Regular A E x := by
  have f : x ∉ (h ∘ panel s) '' openDisk := by
    rw [image_comp]
    exact fun k => hh (image_mono (open_subset hs) k)
  have l : x ∉ h '' lateral := fun k => hh (image_mono lateral_sub k)
  have n : x ∉ T := fun k => no_face hc (t k)
  apply unique_piece (ch.union cc) (B := b '' disk 3) (T := b '' sphere 2) _ _ _
    hb (not_or.mpr ⟨hh,hc⟩) (disk_regular a hb)
  · rw [r]
    rintro y ((k|k)|k)
    · exact Or.inr (Or.inl k)
    · exact Or.inl k
    exact Or.inr (Or.inr k)
  · rw [r]
    exact subset_union_right.trans subset_union_left
  · rw [e,mem_union,or_iff_left l,mem_union,or_iff_left n,Set.mem_sdiff,and_iff_left f]

theorem end_only (a : EndFace N b h s) (c : Wedge N A E h s) (sa : A ⊆ N)
    (hh : x ∈ h '' bar) (hb : x ∈ b '' disk 3)
    (xc : x ∉ (h ∘ panel s) '' sphere 1) : Regular A E x := by
  have e := a.meet.le ⟨hh,hb⟩
  rw [← disk_split,image_union] at e
  exact c.middle sa (e.resolve_right xc)

theorem bridge_only (a : Attachment N b c h) (hh : x ∈ h '' bar)
    (hb : x ∉ b '' disk 3) (hc : x ∉ c '' disk 3) :
    Regular (hull b c h) (boundary b c h) x := by
  have r : Regular (h '' bar) (h '' lateral) x := by
    obtain ⟨z,hz,rfl⟩ := hh
    obtain ⟨p,u,v⟩ := bar_iff.mp hz
    have off {b' : V → V} {s' : ℝ} (d : EndFace N b' h s') (n : h z ∉ b' '' disk 3) :
        z 2 ≠ s' := by
      intro e
      have k : h z ∈ (h ∘ panel s') '' disk 2 := by
        rw [image_comp]
        exact mem_image_of_mem h (panel_disk.mpr ⟨p,u,e⟩)
      exact n (d.meet.ge k).2
    exact (bar_regular hz ⟨v.1.lt_of_ne (off a.back hc).symm,
      v.2.lt_of_ne (off a.front hb)⟩).image hz lateral_sub a.front.bridge
  apply unique_piece ((closed_ball a.front.ball).union (closed_ball a.back.ball)) _ _
    _ hh (not_or.mpr ⟨hb,hc⟩) r
  · rw [hull,union_assoc]
  · exact subset_union_left.trans subset_union_left
  · exact or_iff_right (not_or.mpr ⟨fun k => no_face hb k.1,fun k => no_face hc k.1⟩)

theorem away (a : Attachment N b c h)
    (u : Wedge N (hull b c h) (boundary b c h) h 1)
    (v : Wedge N (hull b c h) (boundary b c h) h (-1))
    (hx : x ∈ hull b c h) (xc : x ∉ corners h) :
    Regular (hull b c h) (boundary b c h) x := by
  by_cases hh : x ∈ h '' bar
  · by_cases hb : x ∈ b '' disk 3
    · exact end_only a.front u a.sub hh hb (fun k => xc (Or.inl k))
    by_cases hc : x ∈ c '' disk 3
    · exact end_only a.back v a.sub hh hc (fun k => xc (Or.inr k))
    exact bridge_only a hh hb hc
  have ch := closed_bridge a.front.bridge
  rcases hx with (r|hb)|hc
  · exact (hh r).elim
  · exact disk_only a.front.ball hb hh (disjoint_left.mp a.apart hb) (closed_ball a.back.ball)
      ch (s := 1) (by norm_num) rfl rfl sdiff_subset
  · refine disk_only a.back.ball hc hh (disjoint_left.mp a.apart.symm hc)
      (closed_ball a.front.ball) ch (s := -1) (by norm_num)
      (T := b '' sphere 2 \ (h ∘ panel 1) '' openDisk) ?_ ?_ sdiff_subset
    · exact union_right_comm _ _ _
    · exact congrArg (fun L => L ∪ h '' lateral) (union_comm _ _)

end Brunnian.Bing.Bend
