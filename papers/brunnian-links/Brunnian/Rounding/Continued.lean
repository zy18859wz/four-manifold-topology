module

public import Brunnian.Rounding.Sides
public import Brunnian.Rounding.Frame

/-!
# A single chart through the closed attaching disk

Compactness gives an injective extension on a neighborhood of the
panel. Remove all images of distant points of the bridge, as well as
any prescribed closed set disjoint from the ball.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend

open Set Function Filter Topology Partner Branched Relative.Tube

variable {N K : Region} {b h : V → V} {s : ℝ}

structure Continued (N : Region) (b h : V → V) (s : ℝ) where
  f : V → V
  O : Region
  W : Region
  source : IsOpen O
  target : IsOpen W
  chart : IsDiff f (plane 3 ∩ O) (N ∩ W)
  panel_in : panel s '' disk 2 ⊆ O
  agrees : EqOn f h (bar ∩ O)
  lower : ∀ z ∈ plane 3 ∩ O, -1 < s * z 2
  ball : ∀ z ∈ plane 3 ∩ O, f z ∈ b '' disk 3 ↔ 1 ≤ s*z 2
  sphere : ∀ z ∈ plane 3 ∩ O, f z ∈ b '' Brunnian.sphere 2 ↔ s*z 2 = 1

theorem continuation (m : Diffeomorphic (sphere 3) N)
    (hs : s^2 = 1) (a : EndFace N b h s) : Nonempty (Continued N b h s) := by
  obtain ⟨F⟩ := Frame.exists_frame m a.ball
  obtain ⟨v,U,hu,cu,hv,mv,ev,bv⟩ := F.bridge hs a
  obtain ⟨g,T,ht,ct,tu,eg,mg,dg⟩ := end_extension hs hu cu hv mv
  have cg (x) (hx : x ∈ panel s '' disk 2) : g x ∈ plane 3 ∩ F.O := by
    rw [eg ⟨panel_subset hs hx,ct hx⟩]
    exact F.mem (sphere_disk_subset 2 (mv hx))
  have below (x) (hx : x ∈ bar ∩ T) (p : s*x 2 < 1) :
      1 < squareSum 0 3 (g x) := by
    rw [eg hx]
    exact bv _ ⟨hx.1,tu hx.2⟩ p
  let f := F.p ∘ g
  have ef : EqOn f h (bar ∩ T) := fun _ hx =>
    (congrArg F.p (eg hx)).trans (ev ⟨hx.1,tu hx.2⟩)
  have i : InjOn f (panel s '' disk 2) := by
    intro x hx y hy eq
    exact a.bridge.inj (panel_subset hs hx) (panel_subset hs hy)
      ((ef ⟨panel_subset hs hx,ct hx⟩).symm.trans (eq.trans (ef ⟨panel_subset hs hy,ct hy⟩)))
  have near (x) (hx : x ∈ panel s '' disk 2) : NearDiff f (plane 3) N x :=
    (near_chart F.source F.target F.chart (cg _ hx)).comp (dg _ hx)
  obtain ⟨L,hl,cl,em⟩ := near_embedding (compact_panel s) i near
  let P (z : V) := -1 < s*z 2 ∧ (f z ∈ b '' disk 3 ↔ 1 ≤ s*z 2) ∧
    (f z ∈ b '' sphere 2 ↔ s*z 2 = 1)
  have pp (x) (hx : x ∈ panel s '' disk 2) : ∀ᶠ z in 𝓝[plane 3] x, P z := by
    have q := sides hs hx (dg x hx) ht (ct hx) mg below
    have t := (dg x hx).tendsto
    have c : Continuous (fun z : V => s*z 2) := by fun_prop
    have u : -1 < s*x 2 := by rw [(signed_eq hs).mpr (panel_disk.mp hx).2.2]; norm_num
    filter_upwards [q,t self_mem_nhdsWithin,
      (t.mono_right nhdsWithin_le_nhds) (F.source.mem_nhds (cg _ hx).2),
      mem_nhdsWithin_of_mem_nhds (c.continuousAt (lt_mem_nhds u))] with z hz p r l
    exact ⟨l,(F.image_iff ⟨p,r⟩ Subset.rfl).trans hz.1,
      (F.image_iff ⟨p,r⟩ (sphere_disk_subset 2)).trans hz.2⟩
  obtain ⟨Q,hq,cq,z⟩ := near_all pp
  let O := (L ∩ T) ∩ Q
  have ho : IsOpen O := (hl.inter ht).inter hq
  have sub : plane 3 ∩ O ⊆ plane 3 ∩ L := fun _ p => ⟨p.1,p.2.1.1⟩
  obtain ⟨W,hw,d⟩ := open_chart m ho (em.restrict sub (em.maps.mono_left sub))
  exact ⟨⟨_,_,_,ho,hw,d,subset_inter (subset_inter cl ct) cq,fun _ p => ef ⟨p.1,p.2.1.2⟩,
    fun _ p => (z _ ⟨p.1,p.2.2⟩).1,fun _ p => (z _ ⟨p.1,p.2.2⟩).2.1,
    fun _ p => (z _ ⟨p.1,p.2.2⟩).2.2⟩⟩

namespace Continued

variable (c : Continued N b h s)

theorem avoid (hs : s^2 = 1) (a : EndFace N b h s)
    (ck : IsClosed K) (dk : Disjoint (b '' disk 3) K) :
    ∃ (U V' : Region), IsOpen U ∧ IsOpen V' ∧ U ⊆ c.O ∧ panel s '' disk 2 ⊆ U ∧
      IsDiff c.f (plane 3 ∩ U) (N ∩ V') ∧
      ∀ z ∈ plane 3 ∩ U, c.f z ∉ K ∧ ∀ L ⊆ bar, c.f z ∈ h '' L ↔ z ∈ L := by
  let D := h '' (bar \ c.O)
  have nd : IsClosed D := ((compact_bar.diff c.source).image_of_continuousOn
    (a.bridge.smooth.continuousOn.mono sdiff_subset)).isClosed
  obtain ⟨P,hp,e,d⟩ := c.chart.pre_open (nd.union ck).isOpen_compl
  refine ⟨_,_,c.source.inter hp,c.target.inter (nd.union ck).isOpen_compl,inter_subset_left,
    ?_,by rw [← inter_assoc,← inter_assoc]; exact d,?_⟩
  · intro z hz
    have p := panel_subset hs hz
    have q := c.panel_in hz
    refine ⟨q,(e.ge ⟨⟨(panel_disk.mp hz).1,q⟩,?_⟩).2⟩
    change c.f z ∉ D ∪ K
    rw [c.agrees ⟨p,q⟩]
    rintro (⟨y,hy,u⟩|r)
    · exact hy.2 ((a.bridge.inj hy.1 p u).symm ▸ q)
    · exact disjoint_left.mp dk (image_mono (sphere_disk_subset 2)
        (a.face (by rw [image_comp]; exact mem_image_of_mem h hz))) r
  · intro z hz
    have p : z ∈ plane 3 ∩ c.O := ⟨hz.1,hz.2.1⟩
    have q : c.f z ∉ D ∪ K := (d.maps ⟨p,hz.2.2⟩).2
    refine ⟨fun r => q (Or.inr r),fun L l => ⟨?_,fun r => ⟨_,r,(c.agrees ⟨l r,p.2⟩).symm⟩⟩⟩
    rintro ⟨y,hy,u⟩
    have yo : y ∈ c.O := by
      by_contra w
      exact q (Or.inl ⟨_,⟨l hy,w⟩,u⟩)
    have e' := c.chart.inj ⟨(bar_iff.mp (l hy)).1,yo⟩ p ((c.agrees ⟨l hy,yo⟩).trans u)
    rwa [← e']

end Continued
end Brunnian.Bing.Bend
