module

public import Brunnian.Rounding.Pieces
public import Brunnian.Rounding.Bars

/-!
# Simultaneous coordinates on an attaching panel

Continue the given ball parametrization through its entire boundary.
Read the bridge in these coordinates on a neighborhood of its end.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend

open Set Function Filter Topology Partner Branched SphericalCharts Relative.Tube

variable {N U : Region} {b h f : V → V} {s : ℝ}

theorem open_chart (m : Diffeomorphic (sphere 3) N) (hu : IsOpen U)
    (h : IsEmb f (plane 3 ∩ U) N) :
    ∃ W : Region, IsOpen W ∧ IsDiff f (plane 3 ∩ U) (N ∩ W) := by
  obtain ⟨W,hw,e⟩ := h.open_inside (of_inside (by decide) (by decide) (n_inside m))
  rw [inside_inter_open _ _ hu,plane_inside] at e
  exact ⟨W,hw,h.on_image Subset.rfl e⟩

structure Frame (N : Region) (b : V → V) where
  p : V → V
  O : Region
  W : Region
  source : IsOpen O
  target : IsOpen W
  chart : IsDiff p (plane 3 ∩ O) (N ∩ W)
  contains : disk 3 ⊆ O
  on_ball : EqOn p b (disk 3)

namespace Frame

theorem exists_frame (m : Diffeomorphic (sphere 3) N) (i : IsEmb b (disk 3) N) :
    Nonempty (Frame N b) := by
  have a : disk 3 ⊆ plane 3 := fun _ h => h.1
  have c := compact_disk 3
  obtain ⟨p,hp⟩ := continue_germs (manifold_disk (by decide) (by decide)) a c Subset.rfl
    (a.trans (plane_inside 3).ge) (i.maps.mono_right (n_inside m).ge)
    (fun _ _ => ⟨univ,isOpen_univ,mem_univ _,by simpa using i⟩)
  have e : EqOn p b (disk 3) := fun _ hx => mem_of_mem_nhdsWithin hx (hp _ hx).2
  have k : InjOn p (disk 3) :=
    fun _ hx _ hy r => i.inj hx hy ((e hx).symm.trans (r.trans (e hy)))
  obtain ⟨O,ho,cu,g⟩ := near_embedding c k (fun _ hx => (hp _ hx).1)
  obtain ⟨W,hw,d⟩ := open_chart m ho g
  exact ⟨⟨_,_,_,ho,hw,d,cu,e⟩⟩

variable (F : Frame N b)

theorem mem {x : V} (hx : x ∈ disk 3) : x ∈ plane 3 ∩ F.O := ⟨hx.1,F.contains hx⟩

theorem ball_target : b '' disk 3 ⊆ N ∩ F.W := by
  rw [← image_congr F.on_ball]
  exact (image_mono (show disk 3 ⊆ plane 3 ∩ F.O from fun _ h => F.mem h)).trans
    F.chart.maps.image_subset

theorem image_iff {x : V} (hx : x ∈ plane 3 ∩ F.O) {L : Region} (l : L ⊆ disk 3) :
    F.p x ∈ b '' L ↔ x ∈ L := by
  rw [← image_congr (F.on_ball.mono l)]
  exact ⟨by
    rintro ⟨y,hy,e⟩
    rwa [← F.chart.inj (F.mem (l hy)) hx e],fun h => ⟨_,h,rfl⟩⟩

theorem bridge (hs : s^2 = 1) (a : EndFace N b h s) :
    ∃ (v : V → V) (U : Region), IsOpen U ∧ panel s '' disk 2 ⊆ U ∧
      IsEmb v (bar ∩ U) (plane 3) ∧ MapsTo v (panel s '' disk 2) (sphere 2) ∧
      EqOn (F.p ∘ v) h (bar ∩ U) ∧
      ∀ z ∈ bar ∩ U, s*z 2 < 1 → 1 < squareSum 0 3 (v z) := by
  obtain ⟨k,hk,l,r⟩ := F.chart.inverse_exists
  obtain ⟨U,hu,he,_⟩ := a.bridge.onto_image.pre_open F.target
  have e : ∀ z ∈ panel s '' disk 2, h z ∈ b '' sphere 2 := by
    intro z hz
    exact a.face (by rw [image_comp]; exact mem_image_of_mem _ hz)
  have c : panel s '' disk 2 ⊆ U := fun _ hz =>
    (he.ge ⟨panel_subset hs hz,
      (F.ball_target (image_mono (sphere_disk_subset 2) (e _ hz))).2⟩).2
  have m : MapsTo h (bar ∩ U) (N ∩ F.W) :=
    fun _ hz => ⟨a.bridge.maps hz.1,(he.le hz).2⟩
  have v := hk.toIsEmb.comp (a.bridge.restrict inter_subset_left m)
  refine ⟨k ∘ h,U,hu,c,v.restrict Subset.rfl (v.maps.mono_right inter_subset_left),
    ?_,fun _ hz => r (m hz),?_⟩
  · intro z hz
    obtain ⟨x,hx,d⟩ := e z hz
    have u := sphere_disk_subset 2 hx
    rw [comp_apply,← d,← F.on_ball u,l (F.mem u)]
    exact hx
  · intro z hz q
    by_contra! bad
    have j : h z ∈ b '' disk 3 := by
      rw [← r (m hz)]
      exact (F.image_iff (hk.maps (m hz)) Subset.rfl).mpr ⟨(hk.maps (m hz)).1,bad⟩
    have u := a.meet.le ⟨mem_image_of_mem h hz.1,j⟩
    rw [image_comp] at u
    obtain ⟨y,hy,d⟩ := u
    have yz := a.bridge.inj (panel_subset hs hy) hz.1 d
    exact q.ne ((signed_eq hs).mpr (yz ▸ (panel_disk.mp hy).2.2))

end Frame
end Brunnian.Bing.Bend
