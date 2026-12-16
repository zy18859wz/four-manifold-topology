module

public import Brunnian.Rounding.Support
public import Brunnian.Rounding.GraphChart

/-!
# Straightening a single marked reentrant corner

The region and its proposed boundary are read in a chart near the
entire attaching panel. The support is closed and arbitrarily small.
It is strictly inside the region where we have the subgraph chart.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend

open Set Function Filter Topology Branched

structure Wedge (N A E : Region) (h : V → V) (s : ℝ) where
  sign : s^2 = 1
  f : V → V
  O : Region
  W : Region
  source : IsOpen O
  target : IsOpen W
  chart : IsDiff f (plane 3 ∩ O) (N ∩ W)
  panel_in : panel s '' disk 2 ⊆ O
  agrees : EqOn f h (panel s '' disk 2)
  region : ∀ z ∈ plane 3 ∩ O, f z ∈ A ↔ alongGap s z ≤ |acrossGap s z|
  edge : ∀ z ∈ plane 3 ∩ O, f z ∈ E ↔ alongGap s z = |acrossGap s z|

def RoundsOn (N A E C U : Region) : Prop :=
  ∃ K : Region, IsClosed K ∧ C ⊆ K ∧ K ⊆ U ∧
    ∃ H : Motion false N (N \ K), ∀ y ∈ (H.last '' A) ∩ K, Regular (H.last '' A) (H.last '' E) y

namespace Wedge

variable {N A E K U : Region} {s d D : ℝ} {h : V → V} {z : V} (c : Wedge N A E h s)

theorem narrow (hu : IsOpen U) (m : (h ∘ panel s) '' sphere 1 ⊆ U) :
    ∃ D : ℝ, 0 < D ∧ D < 1 ∧ box s D ⊆ c.O ∧ c.f '' box s D ⊆ U := by
  obtain ⟨V',hv,e,_⟩ := c.chart.pre_open hu
  have a : panel s '' sphere 1 ⊆ c.O ∩ V' := by
    intro z hz
    have b := image_mono (f := panel s) (sphere_disk_subset 1) hz
    have y := c.panel_in b
    have r : c.f z ∈ U := by
      rw [c.agrees b]
      exact m (by rw [image_comp]; exact mem_image_of_mem h hz)
    exact ⟨y,(e.ge ⟨⟨(panel_circle.mp hz).1,y⟩,r⟩).2⟩
  obtain ⟨D,p,q,k⟩ := small_box c.sign (c.source.inter hv) a
  exact ⟨D,p,q,k.trans inter_subset_left,by
    rintro _ ⟨x,hx,rfl⟩
    exact (e.le ⟨⟨hx.1,(k hx).1⟩,(k hx).2⟩).2⟩

theorem rim (hd : 0 < d) : (h ∘ panel s) '' sphere 1 ⊆ c.f '' box s d := by
  rw [image_comp]
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,window_sub _ _ ⟨(panel_circle.mp hx).1,rim_window c.sign hd hx⟩,
    c.agrees (image_mono (sphere_disk_subset 1) hx)⟩

theorem region_and_edge (q : Graph d) (hd : d ≤ D) (hD : D < 1) (o : box s D ⊆ c.O)
    (sa : A ⊆ N) (se : E ⊆ N)
    (J : Motion false N (N \ K))
    (e : EqOn (J.last ∘ c.f) (c.f ∘ (q.sweep c.sign hd hD).last) (box s D))
    (hz : z ∈ box s D) :
    (c.f z ∈ J.last '' A ↔ z ∈ q.subgraph s) ∧ (c.f z ∈ J.last '' E ↔ z ∈ q.level s) := by
  obtain ⟨x,hx,rfl⟩ := ((q.sweep c.sign hd hD).top sdiff_subset).onto hz
  have hx' : x ∈ plane 3 ∩ c.O := ⟨hx.1,o hx⟩
  have atx {B : Region} (b : B ⊆ N) :
      c.f ((q.sweep c.sign hd hD).last x) ∈ J.last '' B ↔ c.f x ∈ B := by
    rw [← show J.last (c.f x) = c.f ((q.sweep c.sign hd hD).last x) from e hx]
    exact ⟨by
      rintro ⟨y,hy,k⟩
      rwa [← (J.top sdiff_subset).inj (b hy) (c.chart.maps hx').1 k],
      fun hy => ⟨_,hy,rfl⟩⟩
  have v := q.sweep_test c.sign hd hD hx
  exact ⟨(atx sa).trans ((c.region x hx').trans (v.1.symm.trans (and_iff_right hz.1).symm)),
    (atx se).trans ((c.edge x hx').trans (v.2.symm.trans (and_iff_right hz.1).symm))⟩

theorem bent (q : Graph d) (hd : d < D) (hD : D < 1) (o : box s D ⊆ c.O)
    (sa : A ⊆ N) (se : E ⊆ N)
    (J : Motion false N (N \ K))
    (e : EqOn (J.last ∘ c.f) (c.f ∘ (q.sweep c.sign hd.le hD).last) (box s D))
    (hz : z ∈ box s d) (m : c.f z ∈ J.last '' A) :
    Regular (J.last '' A) (J.last '' E) (c.f z) := by
  have big := box_mono s hd.le hz
  have a := c.region_and_edge q hd.le hD o sa se J e big
  have p := a.1.mp m
  have g := near_chart c.source c.target c.chart ⟨hz.1,o big⟩
  have d' : NearDiff c.f (q.subgraph s) (J.last '' A) z := by
    refine g.restrict (fun _ h => h.1) ((image_mono sa).trans J.maps.image_subset) p ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((window_open _ _).mem_nhds (box_window s hd hz).2)] with x hx hv
    exact (c.region_and_edge q hd.le hD o sa se J e (window_sub s D ⟨hx,hv⟩)).1.symm
  exact (regular_iff d' a.2.symm).mp (q.regular c.sign hD big p)

include c in
theorem rounds (cn : IsClosed N) (sa : A ⊆ N) (se : E ⊆ N)
    (hu : IsOpen U) (m : (h ∘ panel s) '' sphere 1 ⊆ U) :
    RoundsOn N A E ((h ∘ panel s) '' sphere 1) U := by
  obtain ⟨D,p,hD,o,k⟩ := c.narrow hu m
  obtain ⟨d,r,hd⟩ := exists_between p
  obtain ⟨q⟩ := Graph.exists_graph r
  have z : box s d ⊆ plane 3 ∩ c.O := fun _ hx => ⟨hx.1,o (box_mono _ hd.le hx)⟩
  have b := compact_box c.sign (hd.trans hD)
  obtain ⟨J,e⟩ := chart_motion c.sign hd.le hD cn c.target c.chart o
    (q.sweep c.sign hd.le hD)
  refine ⟨_,(b.image_of_continuousOn (c.chart.smooth.continuousOn.mono z)).isClosed,c.rim r,
    (image_mono (box_mono _ hd.le)).trans k,J,?_⟩
  rintro _ ⟨hy,x,hx,rfl⟩
  exact c.bent q hd hD o sa se J e hx hy

end Wedge
end Brunnian.Bing.Bend
