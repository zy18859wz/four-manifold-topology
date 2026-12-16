module

public import Brunnian.Links.OrientationGluing
public import Brunnian.Partner.Radial
public import Brunnian.Partner.Cut
public import Brunnian.Partner.Models
public import Brunnian.Geometry.SphereTopology
public import Brunnian.Geometry.PuncturedSphere
public import Brunnian.Units.Round

/-!
# Gluing orientations along concentric solid handles

The open solid handle lies in a single stereographic chart. A smaller
concentric handle leaves a connected open overlap between this chart
and the interior of the drilled exterior. This gives orientability of
the four-sphere directly, without an orientation assumption on spheres.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Partner SphericalCharts KnotUnits

namespace SurgeryOrientation

variable {ι : Type} {X Y : Region} {f : V → V} {u : ι → V → V}

theorem plane_model : ManifoldDim 4 (plane 4) :=
  of_inside (by decide) (by decide) (Subset.antisymm inside_subset (fun _ h =>
    ⟨h,univ,univ,isOpen_univ,isOpen_univ,mem_univ _,.refl _⟩))

theorem plane_orientable : Orientable (plane 4) := by
  refine ⟨⟨fun _ => Disks.planeVolume (by decide),fun _ => continuousOn_const,?_⟩⟩
  intro x hx
  exact ⟨Disks.axis,fun i => velocity_mono inter_subset_left
    (axis_velocity isOpen_univ ⟨hx.1,mem_univ _⟩ i),
    by rw [Disks.volume_axis]; exact one_ne_zero⟩

/-- An ambient orientation restricts by every smooth embedding of equal
dimension, even for subsets whose connectedness has not been established. -/
theorem restrict (m : ManifoldDim 4 Y) (o : Orientable Y) (e : IsEmb f X Y) :
    Orientable X := by
  obtain ⟨W,hw,eq⟩ := e.open_inside m
  apply o.of_local e.smooth (e.maps_inside m)
  intro x hx
  refine ⟨int4 X,W,hx,hw,?_⟩
  rw [inter_eq_self_of_subset_right inside_subset]
  exact e.on_image inside_subset eq

theorem handle_chart : ∃ f, IsEmb f handle (plane 4) := by
  let p := south (4 : Fin 10)
  have hp : p ∈ sphere 4 := south_mem (4 : Fin 10)
  have hn : Round.u p = 0 := by norm_num [Round.u,squareSum02,p,south]
  obtain ⟨g,dg⟩ := punctured_sphere (by decide : 4 < 10) hp
  refine ⟨_,dg.toIsEmb.comp (Round.h_emb.restrict Subset.rfl ?_)⟩
  intro x hx
  refine ⟨Round.h_emb.maps hx,fun e => ?_⟩
  exact (Round.u_pos (Round.h_maps hx)).ne' ((congrArg Round.u e).trans hn)

theorem handle_frame (m : ManifoldDim 4 Y) (h : IsEmb f handle Y) :
    Nonempty (Frame Y (f '' int4 handle)) := by
  obtain ⟨g,hg⟩ := handle_chart
  obtain ⟨W,hw,ew⟩ := hg.open_inside plane_model
  obtain ⟨U,hu,eu⟩ := h.open_inside m
  obtain ⟨k,dk,_,_⟩ := (hg.on_image inside_subset ew).inverse_exists
  have e : f '' int4 handle = Y ∩ U := eu
  rw [e]
  exact frame_of_chart hw hu ((h.on_image inside_subset eu).comp dk)

abbrev smaller (u : ι → V → V) (r : ι → ℝ) := fun i => u i ∘ dilate (r i)

theorem small_emb {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : IsEmb (dilate r) handle (int4 handle) :=
  fiberBall_inside (standard_handle SphereTopology.sphere_two) hr.1 (by simpa using hr.2)

variable {r : ι → ℝ}

theorem small_tubes (t : Tubes handle Y u) (hr : ∀ i, r i ∈ Ioo (0 : ℝ) 1) :
    Tubes handle Y (smaller u r) := by
  refine ⟨fun i => (t.emb i).comp (emb_region (small_emb (hr i))),fun i j ne => ?_⟩
  simp only [smaller,image_comp]
  exact (t.disjoint ne).mono (image_mono (emb_region (small_emb (hr i))).maps.image_subset)
    (image_mono (emb_region (small_emb (hr j))).maps.image_subset)

theorem shell_eq {a : ℝ} (ha : 0 < a) : (fun z : ℝ × V => dilate z.1 z.2) '' (Ioo a 1 ×ˢ seam) =
    int4 handle \ dilate a '' handle := by
  have std := standard_handle SphereTopology.sphere_two
  ext x
  rw [mem_sdiff,handle_inside_iff std,ball_iff ha]
  constructor
  · rintro ⟨⟨r,y⟩,⟨hr,hy⟩,rfl⟩
    obtain ⟨hc,he⟩ := seam_iff.mp hy
    have eq : rad (dilate r y) = r := by
      rw [rad_dilate (ha.le.trans hr.1.le),he,mul_one]
    exact ⟨⟨dilate_cylinder _ hc,eq.trans_lt hr.2⟩,
      fun a => hr.1.not_ge (eq.ge.trans a.2)⟩
  rintro ⟨⟨hc,hx⟩,n⟩
  have b : a < rad x := lt_of_not_ge fun a => n ⟨hc,a⟩
  have r : 0 < rad x := lt_trans ha b
  refine ⟨(rad x,dilate (rad x)⁻¹ x),⟨⟨b,hx⟩,seam_iff.mpr ⟨dilate_cylinder _ hc,?_⟩⟩,
    dilate_inv r.ne' _⟩
  rw [rad_dilate (inv_pos.mpr r).le,inv_mul_cancel₀ r.ne']

theorem shell_connected {a : ℝ} (ha : 0 < a) : IsPreconnected (int4 handle \ dilate a '' handle) := by
  rw [← shell_eq ha]
  refine (isPreconnected_Ioo.prod connected_seam.isPreconnected).image _ ?_
  apply Continuous.continuousOn
  apply continuous_pi
  intro i
  simp only [dilate,fiberBall]
  split_ifs <;> fun_prop

theorem overlap [Finite ι] (t : Tubes handle Y u) (m : ManifoldDim 4 Y)
    (hr : ∀ i, r i ∈ Ioo (0 : ℝ) 1) (i : ι) :
    int4 (drill handle Y (smaller u r)) ∩ u i '' int4 handle =
      u i '' (int4 handle \ dilate (r i) '' handle) := by
  rw [((small_tubes t hr).exterior m standard_shapes.handleMan standard_shapes.handleCpt).2.1]
  ext x
  constructor
  · rintro ⟨h,z,hz,rfl⟩
    refine ⟨z,⟨hz,?_⟩,rfl⟩
    rintro ⟨y,hy,rfl⟩
    exact h.2 (mem_iUnion.mpr ⟨i,y,hy,rfl⟩)
  rintro ⟨z,⟨hz,n⟩,rfl⟩
  refine ⟨⟨(t.emb i).maps (inside_subset hz),?_⟩,z,hz,rfl⟩
  intro h
  obtain ⟨j,y,hy,ey⟩ := mem_iUnion.mp h
  have eq : u j (dilate (r j) y) = u i z := ey
  have a := (emb_region (small_emb (hr j))).maps hy
  by_cases e : i = j
  · subst j
    exact n ⟨y,hy,(t.emb i).inj a (inside_subset hz) eq⟩
  exact disjoint_left.mp (t.disjoint e) ⟨z,inside_subset hz,rfl⟩ ⟨_,a,eq⟩

/-- An orientation of the exterior of the *smaller* handles suffices.
Only the untouched open annuli are used for the sign comparison. -/
theorem of_smaller [Finite ι] (t : Tubes handle Y u) (m : ManifoldDim 4 Y)
    (c : int4 Y = Y) (hr : ∀ i, r i ∈ Ioo (0 : ℝ) 1)
    (o : Orientable (drill handle Y (smaller u r))) : Orientable Y := by
  obtain ⟨ω⟩ := o
  let H := fun i => u i '' int4 handle
  have cover : Y ⊆ int4 (drill handle Y (smaller u r)) ∪ ⋃ i, H i := by
    rw [((small_tubes t hr).exterior m standard_shapes.handleMan standard_shapes.handleCpt).2.1,c]
    intro x hx
    by_cases a : x ∈ ⋃ i, smaller u r i '' handle
    · obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp a
      exact Or.inr (mem_iUnion.mpr ⟨i,_,(small_emb (hr i)).maps hy,rfl⟩)
    exact Or.inl ⟨hx,a⟩
  have h (i : ι) : Nonempty (Frame Y (H i)) := handle_frame m (emb_region (t.emb i))
  obtain ⟨η,_⟩ := extend ω (fun i => (h i).some) m drill_subset cover
    (fun i => (emb_region (t.emb i)).open_inside m)
    (fun _ _ ne => (t.disjoint ne).mono (image_mono inside_subset) (image_mono inside_subset))
    (fun i => by
      unfold H
      rw [overlap t m hr]
      exact (shell_connected (hr i).1).image _ ((t.emb i).smooth.continuousOn.mono
        (sdiff_subset.trans inside_subset)))
  exact ⟨η⟩

/-- Direct orientation of the round four-sphere. The exterior of one
smaller handle misses a point, so it has a stereographic chart. -/
theorem sphere_orientable : Orientable (sphere 4) := by
  have m : ManifoldDim 4 (sphere 4) := of_inside (by decide) (by decide) sphere4_interior
  have t : Tubes handle (sphere 4) (fun _ : Unit => Round.h) := by
    refine ⟨fun _ => ?_,fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
    rw [sphere4_interior]
    exact Round.h_emb
  let a := fun _ : Unit => (1/2 : ℝ)
  have ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1 := by intro i; constructor <;> norm_num [a]
  apply of_smaller t m sphere4_interior ha
  obtain ⟨x,hx⟩ := connected_seam.nonempty
  have z := (small_emb (ha ())).maps (seam_subset_handle hx)
  let v := smaller (fun _ : Unit => Round.h) a
  obtain ⟨f,d⟩ := punctured_sphere (by decide : 4 < 10)
    ((small_tubes t ha).maps () (inside_subset z))
  have sub : drill handle (sphere 4) v ⊆ sphere 4 \ {v () (dilate (a ()) x)} := by
    intro y hy
    exact ⟨drill_subset hy,fun e => (mem_drill.mp hy).2 () ⟨_,z,(mem_singleton_iff.mp e).symm⟩⟩
  exact restrict plane_model plane_orientable
    (d.toIsEmb.restrict sub (fun _ hy => d.maps (sub hy)))

end SurgeryOrientation
end Brunnian
