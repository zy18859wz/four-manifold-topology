module

public import Brunnian.Rounding.Wedge

/-!
# Ordinary charts away from the rims

In the interior of the attaching panel both sides are present.
Elsewhere the individual pieces have their ordinary boundary.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend

open Set Function Filter Topology Branched Partner SphericalCharts Packing
open Relative.Fibers Relative.Tube

variable {N A E : Region} {x : V} {b h : V → V} {s : ℝ}

theorem plane_inside (n : ℕ) : inside n (plane n) = plane n :=
  Subset.antisymm inside_subset (fun _ h =>
    ⟨h,univ,univ,isOpen_univ,isOpen_univ,mem_univ _,.refl _⟩)

theorem n_inside (m : Diffeomorphic (sphere 3) N) : inside 3 N = N := by
  obtain ⟨f,hf⟩ := m
  rw [← hf.image_inside,SphericalCharts.interior_sphere (by decide),hf.image]

theorem n_closed (m : Diffeomorphic (sphere 3) N) : IsClosed N := by
  obtain ⟨f,hf⟩ := m
  rw [← hf.image]
  exact ((Relative.compact_sphere 3).image_of_continuousOn hf.smooth.continuousOn).isClosed

theorem plane_regular (hx : x ∈ plane 3) : Regular (plane 3) ∅ x := by
  have m := of_inside (n := 3) (by decide) (by decide) (plane_inside _)
  exact ⟨m.2.2 _ hx,iff_of_false (fun h => h.2 ((plane_inside _).ge hx)) id⟩

theorem Wedge.middle (c : Wedge N A E h s) (sa : A ⊆ N)
    (hx : x ∈ (h ∘ panel s) '' openDisk) : Regular A E x := by
  rw [image_comp] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  have v := panel_open.mp hz
  have a := panel_disk.mpr ⟨v.1,v.2.1.le,v.2.2⟩
  rw [← c.agrees a]
  have g := near_chart c.source c.target c.chart ⟨v.1,c.panel_in a⟩
  have k : NearDiff c.f (plane 3) A z := by
    refine g.restrict Subset.rfl sa v.1 ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (c.source.mem_nhds
      (c.panel_in a)),mem_nhdsWithin_of_mem_nhds
      (first_sm.continuous.continuousAt (gt_mem_nhds v.2.1))] with y hy yo b
    exact iff_of_true hy ((c.region y ⟨hy,yo⟩).mpr
      ((hull_test _ _).mpr (Or.inl (le_of_lt b))))
  have n : c.f z ∉ E := by
    intro p
    rcases (boundary_test _ _).mp ((c.edge z ⟨v.1,c.panel_in a⟩).mp p) with e|e
    · exact v.2.1.not_ge e.1
    · exact v.2.1.ne e.1
  exact (regular_iff k (iff_of_false (show z ∉ (∅ : Region) from id) n)).mp (plane_regular v.1)

theorem disk_regular (hb : IsEmb b (disk 3) N) (hx : x ∈ b '' disk 3) :
    Regular (b '' disk 3) (b '' sphere 2) x := by
  have m := hb.onto_image.manifoldDim (manifold_disk (by decide) (by decide))
  exact ⟨m.2.2 _ hx,by rw [← hb.onto_image.image_edge,edge_disk]⟩

def tube : Region := {z ∈ plane 3 | fstSq z ≤ 1}

theorem tube_model : ManifoldDim 3 tube := by
  have e : tube = Packing.prod 2 (disk 2) (plane 1) := by
    ext z
    have a : z ∈ plane 3 ↔ left 2 z ∈ plane 2 ∧ right 2 z ∈ plane 1 :=
      Set.ext_iff.mp (prod_planes 2 1).symm z
    change z ∈ plane 3 ∧ fstSq z ≤ 1 ↔
      (left 2 z ∈ plane 2 ∧ squareSum 0 2 (left 2 z) ≤ 1) ∧ right 2 z ∈ plane 1
    rw [left_sq,first_eq,a]
    tauto
  rw [e]
  refine ⟨by decide,by decide,fun z hz => ?_⟩
  rw [show half 3 = Packing.prod 2 (half 2) (plane 1) from
    (prod_half (m := 2) (by decide) 1).symm]
  exact prod_chart (n := 1) (j := 1) (by decide) (by decide)
    (fun _ h => h.1) Subset.rfl (fun _ h => h.1) Subset.rfl
    ((manifold_disk (n := 2) (by decide) (by decide)).2.2 _ hz.1)
    ⟨univ,univ,isOpen_univ,isOpen_univ,mem_univ _,.refl _⟩

theorem tube_edge (hx : x ∈ tube) : x ∈ edge 3 tube ↔ fstSq x = 1 := by
  constructor
  · intro e
    refine hx.2.eq_of_not_lt ?_
    intro k
    let U := {z : V | fstSq z < 1}
    have hu : IsOpen U := isOpen_lt first_sm.continuous continuous_const
    exact e.2 (inside_of_agree ((plane_inside _).ge hx.1) hu k
      (Set.ext fun _ => ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,le_of_lt a.2⟩,a.2⟩⟩))
  · intro e
    refine ⟨hx,fun p => ?_⟩
    obtain ⟨W,hw,hxW,sub⟩ := plane_local (show tube ⊆ plane 3 from fun _ h => h.1) p
    have hc : Continuous (fun t : ℝ => t • x) := by fun_prop
    have ho : (fun t : ℝ => t • x) ⁻¹' W ∈ 𝓝 1 :=
      hc.continuousAt.preimage_mem_nhds (hw.mem_nhds (by simpa))
    obtain ⟨a,b,h,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp ho
    obtain ⟨t,ht,htb⟩ := exists_between h.2
    have hd := (sub ⟨plane_smul hx.1 t,hi ⟨h.1.trans ht,htb⟩⟩).2
    rw [first_scale,e] at hd
    nlinarith

theorem bar_regular (hx : x ∈ bar) (h : x 2 ∈ Ioo (-1:ℝ) 1) : Regular bar lateral x := by
  obtain ⟨a,p,b⟩ := bar_iff.mp hx
  have v : x ∈ tube := ⟨a,p⟩
  have k : Regular tube lateral x :=
    ⟨tube_model.2.2 _ v,(tube_edge v).trans (by rw [lateral_iff,and_iff_right a,and_iff_left b])⟩
  refine k.local v ?_ Iff.rfl
  filter_upwards [((isOpen_Ioo.preimage (continuous_apply (2 : Fin 10))).mem_nhds h)]
    with z hz
  rw [bar_iff,and_iff_left (Ioo_subset_Icc_self hz)]
  rfl

end Brunnian.Bing.Bend
