module

public import Brunnian.Rounding.Bars
public import Brunnian.Rounding.Pieces

/-!
# Detecting the two sides of a continued end

The panel lies on the unit sphere. Near its entire closed disk,
openness on the continued end plane excludes further preimages of
that sphere. Both strict sides are locally convex. One side has a
prescribed exterior point, and openness in dimension three gives
an interior point for the other.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend

open Set Function Filter Topology Partner Branched SphericalCharts Relative.Tube Relative.Fibers

variable {x : V} {s : ℝ} {U : Region} {g : V → V}

theorem end_diff (s : ℝ) : IsDiff (panel s) (plane 2) (endPlane s) := by
  refine ⟨⟨fun _ _ => ⟨panel_plane _ _,rfl⟩,.of_contDiff (panel_smooth s),foot,
    fun _ h => unpack2 h,.of_contDiff smooth_foot⟩,?_⟩
  intro z hz
  exact ⟨_,foot_plane _,show panel s (foot z) = z from panel_in hz.1 hz.2⟩

theorem end_germ (h : NearDiff g (plane 3) (plane 3) x) (hx : x ∈ endPlane s ∩ U)
    (hu : IsOpen U) (e : MapsTo g (endPlane s ∩ U) (sphere 2)) :
    NearDiff g (endPlane s) (sphere 2) x := by
  obtain ⟨A,B,ha,_,hxa,d⟩ := h
  have i : endPlane s ∩ (A ∩ U) ⊆ plane 3 ∩ A := fun _ a => ⟨a.1.1,a.2.1⟩
  have m := of_inside (n := 2) (by decide) (by decide)
    (SphericalCharts.interior_sphere (by decide))
  have em := d.toIsEmb.restrict i (Y' := sphere 2) (fun _ a => e ⟨a.1,a.2.2⟩)
  have p : inside 2 (endPlane s) = endPlane s := by
    rw [← (end_diff s).image_inside,plane_inside,(end_diff s).image]
  obtain ⟨W,hw,eq⟩ := em.open_inside m
  rw [inside_inter_open _ _ (ha.inter hu),p] at eq
  exact ⟨_,_,ha.inter hu,hw,⟨hx.1,hxa.2,hx.2⟩,em.on_image Subset.rfl eq⟩

theorem shrink_point (x : V) (h : U ∈ 𝓝 x) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t • x ∈ U := by
  have c : Continuous (fun t : ℝ => t • x) := by fun_prop
  have a : (fun t : ℝ => t • x) ⁻¹' U ∈ 𝓝 1 :=
    c.continuousAt.preimage_mem_nhds (by simpa)
  obtain ⟨b,d,hd,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp a
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hd.1 (show (0:ℝ) < 1 from zero_lt_one))
  exact ⟨t,(max_lt_iff.mp ht).2,ht',k ⟨(max_lt_iff.mp ht).1,ht'.trans hd.2⟩⟩

theorem below_point (hs : s^2 = 1) (hx : x ∈ panel s '' disk 2) (h : U ∈ 𝓝 x) :
    ∃ z ∈ bar, z ∈ U ∧ s*z 2 < 1 := by
  obtain ⟨a,b,c⟩ := panel_disk.mp hx
  obtain ⟨t,p,q,k⟩ := shrink_point x h
  have e : s * (t • x) 2 = t := by
    rw [Pi.smul_apply,smul_eq_mul,mul_left_comm,(signed_eq hs).mpr c,mul_one]
  refine ⟨_,bar_iff.mpr ⟨plane_smul a t,?_,(signed_interval hs).mpr ?_⟩,k,e.trans_lt q⟩
  · rw [first_scale]
    exact (mul_le_of_le_one_right (sq_nonneg _) b).trans (by nlinarith)
  · rw [e]
    exact ⟨by linarith,q.le⟩

theorem inside_point (hx : x ∈ sphere 2) (h : U ∈ 𝓝 x) :
    ∃ z ∈ plane 3 ∩ U, squareSum 0 3 z < 1 := by
  obtain ⟨t,p,q,k⟩ := shrink_point x h
  refine ⟨_,⟨plane_smul hx.1 t,k⟩,?_⟩
  rw [squareSum_smul,hx.2]
  nlinarith

theorem convex_sides (s : ℝ) :
    Convex ℝ {z ∈ plane 3 | s*z 2 < 1} ∧ Convex ℝ {z ∈ plane 3 | 1 < s*z 2} := by
  constructor
  · intro x hx y hy a b ha hb e
    refine ⟨plane_convex _ hx.1 hy.1 ha hb e,?_⟩
    change s * (a*x 2+b*y 2) < 1
    rw [mul_add,mul_left_comm s a,mul_left_comm s b]
    rcases ha.eq_or_lt with h|h
    · rw [← h,zero_add] at e
      simpa [← h,e] using hy.2
    linarith only [e,mul_lt_mul_of_pos_left hx.2 h,mul_le_mul_of_nonneg_left hy.2.le hb]
  · intro x hx y hy a b ha hb e
    refine ⟨plane_convex _ hx.1 hy.1 ha hb e,?_⟩
    change 1 < s * (a*x 2+b*y 2)
    rw [mul_add,mul_left_comm s a,mul_left_comm s b]
    rcases ha.eq_or_lt with h|h
    · rw [← h,zero_add] at e
      simpa [← h,e] using hy.2
    linarith only [e,mul_lt_mul_of_pos_left hx.2 h,mul_le_mul_of_nonneg_left hy.2.le hb]

theorem sides (hs : s^2 = 1) (hx : x ∈ panel s '' disk 2)
    (h : NearDiff g (plane 3) (plane 3) x) (hu : IsOpen U) (hxu : x ∈ U)
    (e : MapsTo g (endPlane s ∩ U) (sphere 2))
    (below : ∀ z ∈ bar ∩ U, s*z 2 < 1 → 1 < squareSum 0 3 (g z)) :
    ∀ᶠ z in 𝓝[plane 3] x, (g z ∈ disk 3 ↔ 1 ≤ s*z 2) ∧ (g z ∈ sphere 2 ↔ s*z 2 = 1) := by
  have endx : x ∈ endPlane s ∩ U :=
    ⟨⟨(panel_disk.mp hx).1,(panel_disk.mp hx).2.2⟩,hxu⟩
  obtain ⟨W,hw,hxW,reflect⟩ := open_near
    (h.saturates (A := endPlane s) (fun _ a => a.1) (end_germ h endx hu e))
  obtain ⟨A,B,ha,hb,hxa,d⟩ := h
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (((hw.inter ha).inter hu).mem_nhds ⟨⟨hxW,hxa.2⟩,hxu⟩)
  let R := Metric.ball x r
  have o : IsOpen R := Metric.isOpen_ball
  have xr : x ∈ R := Metric.mem_ball_self hr
  have m : plane 3 ∩ R ⊆ plane 3 ∩ A := fun _ p => ⟨p.1,(sub p.2).1.2⟩
  have level (z) (hz : z ∈ plane 3 ∩ R) : g z ∈ sphere 2 ↔ s*z 2 = 1 :=
    (reflect z ⟨hz.1,(sub hz.2).1.1⟩).symm.trans
      ((and_iff_right hz.1).trans (signed_eq hs).symm)
  have cf : ContinuousOn (squareSum 0 3 ∘ g) (plane 3 ∩ R) :=
    length_sm.continuous.comp_continuousOn (d.smooth.continuousOn.mono m)
  let L := {z ∈ plane 3 | s*z 2 < 1} ∩ R
  let H := {z ∈ plane 3 | 1 < s*z 2} ∩ R
  have cl : Convex ℝ L := (convex_sides s).1.inter (convex_ball _ _)
  have ch : Convex ℝ H := (convex_sides s).2.inter (convex_ball _ _)
  have l : L ⊆ plane 3 ∩ R := fun _ p => ⟨p.1.1,p.2⟩
  have k : H ⊆ plane 3 ∩ R := fun _ p => ⟨p.1.1,p.2⟩
  obtain ⟨y,hy,yr,yl⟩ := below_point hs hx (o.mem_nhds xr)
  have by' := below y ⟨hy,(sub yr).2⟩ yl
  have yL : y ∈ L := ⟨⟨(bar_iff.mp hy).1,yl⟩,yr⟩
  have low (z) (hz : z ∈ L) : 1 < squareSum 0 3 (g z) := by
    by_contra! bad
    obtain ⟨v,hv,w⟩ := cl.isPreconnected.intermediate_value hz yL (cf.mono l)
      (show (1:ℝ) ∈ _ from ⟨bad,by'.le⟩)
    exact hv.1.2.ne ((level v (l hv)).mp ⟨(d.maps (m (l hv))).1,w⟩)
  obtain ⟨O,ho,d'⟩ := d.post_open o
  obtain ⟨w,hw',wi⟩ := inside_point (e endx)
    ((hb.inter ho).mem_nhds ⟨(d.maps hxa).2,(d'.maps ⟨hxa,xr⟩).2⟩)
  obtain ⟨u,hu',rfl⟩ := d'.onto ⟨⟨hw'.1,hw'.2.1⟩,hw'.2.2⟩
  have uH : u ∈ H := by
    refine ⟨⟨hu'.1.1,?_⟩,hu'.2⟩
    rcases lt_trichotomy (s*u 2) 1 with t|t|t
    · exact ((low _ ⟨⟨hu'.1.1,t⟩,hu'.2⟩).not_ge wi.le).elim
    · exact (wi.ne ((level _ ⟨hu'.1.1,hu'.2⟩).mpr t).2).elim
    exact t
  have high (z) (hz : z ∈ H) : squareSum 0 3 (g z) < 1 := by
    by_contra! bad
    obtain ⟨v,hv,w⟩ := ch.isPreconnected.intermediate_value uH hz (cf.mono k)
      (show (1:ℝ) ∈ _ from ⟨wi.le,bad⟩)
    exact hv.1.2.ne' ((level v (k hv)).mp ⟨(d.maps (m (k hv))).1,w⟩)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (o.mem_nhds xr)]
    with z hz hzR
  have a := level z ⟨hz,hzR⟩
  refine ⟨⟨fun p => le_of_not_gt fun t => (low z ⟨⟨hz,t⟩,hzR⟩).not_ge p.2,?_⟩,a⟩
  intro t
  rcases t.eq_or_lt with t|t
  · exact sphere_disk_subset 2 (a.mpr t.symm)
  exact ⟨(d.maps (m ⟨hz,hzR⟩)).1,(high z ⟨⟨hz,t⟩,hzR⟩).le⟩

end Brunnian.Bing.Bend
