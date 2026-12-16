module

public import Brunnian.Disk.Continue

/-!
# The continuation points to the correct side

Openness on the continued wall excludes any further preimages of the
ambient sphere. A convex half-neighborhood on the original side contains
a point in the prescribed block. The intermediate value theorem then
determines the side of every image in that half-neighborhood.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube

open Set Function Filter Topology KnotUnits Stereo SphericalCharts Packing Partner Fibers Branched

variable {x : V} {f : V → V} {U : Region}

def slab : Region := {x ∈ plane 4 | sndSq x ≤ 1}

theorem wall_eq : wall = Packing.prod 2 (plane 2) (sphere 1) := by
  ext z
  change z ∈ plane 4 ∧ sndSq z = 1 ↔
    left 2 z ∈ plane 2 ∧ right 2 z ∈ plane 2 ∧ squareSum 0 2 (right 2 z) = 1
  rw [Puncture.sq_right,second_eq,← Puncture.plane_eq]
  tauto

theorem slab_eq : slab = Packing.prod 2 (plane 2) (disk 2) := by
  ext z
  change z ∈ plane 4 ∧ sndSq z ≤ 1 ↔
    left 2 z ∈ plane 2 ∧ right 2 z ∈ plane 2 ∧ squareSum 0 2 (right 2 z) ≤ 1
  rw [Puncture.sq_right,second_eq,← Puncture.plane_eq]
  tauto

theorem slab_manifold : ManifoldDim 4 slab := by
  rw [slab_eq]
  have md : ManifoldDim 4 (Packing.prod 2 (disk 2) (plane 2)) := by
    refine ⟨by decide,by decide,fun z hz => ?_⟩
    rw [show half 4 = Packing.prod 2 (half 2) (plane 2) from
      (prod_half (m := 2) (by decide) 2).symm]
    exact prod_chart (n := 2) (j := 2) (by decide) (by decide)
      (fun _ h => h.1) Subset.rfl (fun _ h => h.1) Subset.rfl
      ((manifold_disk (n := 2) (by decide) (by decide)).2.2 _ hz.1)
      ⟨univ,univ,isOpen_univ,isOpen_univ,mem_univ _,⟨id,IsDiff.id _⟩⟩
  exact (swap_diff (m := 2) (n := 2) (X := disk 2) (Y := plane 2)
    (by decide) (fun _ h => h.1) Subset.rfl).manifoldDim md

theorem wall_interior : inside 3 wall = wall := by
  rw [wall_eq]
  refine Subset.antisymm inside_subset fun z hz => ⟨hz,?_⟩
  rw [show plane 3 = Packing.prod 2 (plane 2) (plane 1) from (prod_planes 2 1).symm]
  exact prod_chart (n := 2) (j := 1) (by decide) (by decide) Subset.rfl
    (fun _ h => h.1) Subset.rfl Subset.rfl
    ⟨univ,univ,isOpen_univ,isOpen_univ,mem_univ _,⟨id,IsDiff.id _⟩⟩
    (((interior_sphere (n := 1) (by decide)).ge hz.2).2)

theorem wall_germ (h : NearDiff f (plane 4) (plane 4) x) (hx : x ∈ wall ∩ U)
    (ho : IsOpen U) (e : MapsTo f (wall ∩ U) (sphere 3)) :
    NearDiff f wall (sphere 3) x := by
  obtain ⟨A,B,ha,_,hxa,d⟩ := h
  have s : wall ∩ (A ∩ U) ⊆ plane 4 ∩ A := fun _ g => ⟨g.1.1,g.2.1⟩
  have m := of_inside (n := 3) (by decide) (by decide) (interior_sphere (by decide))
  have em := d.toIsEmb.restrict s (Y' := sphere 3) (fun _ g => e ⟨g.1,g.2.2⟩)
  obtain ⟨W,hw,eq⟩ := em.open_inside m
  rw [inside_inter_open _ _ (ha.inter ho),wall_interior] at eq
  exact ⟨_,_,ha.inter ho,hw,⟨hx.1,hxa.2,hx.2⟩,em.on_image Subset.rfl eq⟩

theorem inner_point (hx : x ∈ block) (h : U ∈ 𝓝 x) :
    ∃ z ∈ block, z ∈ U ∧ sndSq z < 1 := by
  have c : Continuous (fun t : ℝ => t • x) := by fun_prop
  have a : (fun t : ℝ => t • x) ⁻¹' U ∈ 𝓝 1 :=
    c.continuousAt.preimage_mem_nhds (by simpa)
  obtain ⟨b,d,hd,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp a
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hd.1 (show (0:ℝ) < 1 from zero_lt_one))
  obtain ⟨p,q⟩ := max_lt_iff.mp ht
  obtain ⟨hp,hf,hs⟩ := block_iff.mp hx
  have e : t^2 < 1 := by nlinarith
  have l : sndSq (t • x) < 1 := by
    rw [second_scale]
    exact (mul_le_of_le_one_right (sq_nonneg _) hs).trans_lt e
  refine ⟨_,block_iff.mpr ⟨plane_smul hp _,?_,l.le⟩,k ⟨p,ht'.trans hd.2⟩,l⟩
  rw [first_scale]
  exact (mul_le_of_le_one_right (sq_nonneg _) hf).trans e.le

theorem inward (hx : x ∈ block) (h : NearDiff f (plane 4) (plane 4) x)
    (hu : IsOpen U) (hxu : x ∈ U) (e : MapsTo f (wall ∩ U) (sphere 3))
    (inner : ∀ x ∈ block, sndSq x < 1 → squareSum 0 4 (f x) < 1) :
    ∀ᶠ y in 𝓝[slab] x, f y ∈ disk 4 ∧ (f y ∈ sphere 3 ↔ sndSq y = 1) := by
  have q : ∀ᶠ y in 𝓝[plane 4] x, y ∈ wall ↔ f y ∈ sphere 3 := by
    by_cases w : sndSq x = 1
    · exact h.saturates (fun _ a => a.1) (wall_germ h ⟨⟨hx.1,w⟩,hxu⟩ hu e)
    have a := (block_iff.mp hx).2.2.lt_of_ne w
    have b := inner x hx a
    have c := size_smooth.continuous.continuousAt.tendsto.comp
      (h.tendsto.mono_right nhdsWithin_le_nhds)
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (second_sm.continuous.continuousAt (gt_mem_nhds a)),c (gt_mem_nhds b)] with y hy hz
    exact iff_of_false (fun p => (show sndSq y < 1 from hy).ne p.2)
      (fun p => (show squareSum 0 4 (f y) < 1 from hz).ne p.2)
  obtain ⟨W,hw,hxW,reflect⟩ := open_near q
  obtain ⟨A,B,ha,_,hxa,d⟩ := h
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp ((hw.inter ha).mem_nhds ⟨hxW,hxa.2⟩)
  let S := {y ∈ plane 4 | sndSq y < 1} ∩ Metric.ball x r
  have c : Convex ℝ S := core_interior_convex.inter (convex_ball _ _)
  have u : S ⊆ plane 4 ∩ A := fun _ a => ⟨a.1.1,(sub a.2).2⟩
  have cf : ContinuousOn (squareSum 0 4 ∘ f) S :=
    size_smooth.continuous.comp_continuousOn (d.smooth.continuousOn.mono u)
  obtain ⟨z,hz,hzb,hz'⟩ := inner_point hx (Metric.ball_mem_nhds _ hr)
  have zs : z ∈ S := ⟨⟨hz.1,hz'⟩,hzb⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds x hr)] with y hy hyb
  have k := reflect y ⟨hy.1,(sub hyb).1⟩
  refine ⟨⟨(d.maps ⟨hy.1,(sub hyb).2⟩).1,?_⟩,
    k.symm.trans (and_iff_right hy.1)⟩
  rcases hy.2.eq_or_lt with g|g
  · exact (k.mp ⟨hy.1,g⟩).2.le
  by_contra! bad
  obtain ⟨v,hv,s⟩ := c.isPreconnected.intermediate_value zs ⟨⟨hy.1,g⟩,hyb⟩ cf
    (show (1:ℝ) ∈ _ from ⟨(inner z hz hz').le,bad.le⟩)
  exact hv.1.2.ne ((reflect v ⟨hv.1.1,(sub hv.2).1⟩).mpr ⟨(d.maps (u hv)).1,s⟩).2

end Brunnian.Relative.Tube
