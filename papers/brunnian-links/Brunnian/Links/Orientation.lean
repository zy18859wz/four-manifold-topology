module

public import Brunnian.Links.OrientationHandles
public import Brunnian.Partner.Continuation
public import Brunnian.Disk.Compact
public import Brunnian.Surgery.Closed
public import Brunnian.Links.Models

/-!
# Orientability of the three manifolds of a sphere link

The two exterior models embed in the four-sphere. The ordinary surgery
diagram embeds its drilled exterior in the same sphere, including the
boundary. Continue this embedding to a neighborhood of the compact
exterior. Shrinking each removed handle by a small amount now supplies
a connected annular overlap on which to compare the orientations.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Partner SurgeryOrientation Topology Filter

variable {ι : Type} {M : Four} {u : ι → V → V} {U Y : Region} {f : V → V}

namespace SurgeryOrientation

/-- A neighborhood of the boundary of a solid handle contains a
closed shell of positive width. -/
theorem near_seam (e : IsEmb f handle Y) (ho : IsOpen U) (s : MapsTo f seam U) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∀ x ∈ handle, r ≤ rad x → f x ∈ U := by
  obtain ⟨W,hw,k⟩ := continuousOn_iff'.mp e.smooth.continuousOn U ho
  by_cases a : (handle \ W).Nonempty
  · obtain ⟨z,hz,hm⟩ := (standard_shapes.handleCpt.diff hw).exists_isMaxOn a
      continuous_rad.continuousOn
    obtain ⟨hc,hl⟩ := handle_iff.mp hz.1
    have h : rad z < 1 := hl.lt_of_ne fun b =>
      hz.2 (k.le ⟨s (seam_iff.mpr ⟨hc,b⟩),hz.1⟩).1
    obtain ⟨r,hr,hr'⟩ := exists_between h
    refine ⟨r,⟨(rad_nonneg z).trans_lt hr,hr'⟩,fun x hx b => ?_⟩
    have w : x ∈ W := by_contra fun n => hr.not_ge (b.trans (hm ⟨hx,n⟩))
    exact (k.ge ⟨w,hx⟩).1
  refine ⟨1/2,by constructor <;> norm_num,fun x hx _ => ?_⟩
  have w : x ∈ W := by_contra fun n => a ⟨x,hx,n⟩
  exact (k.ge ⟨w,hx⟩).1

/-- Each radius can be chosen independently. -/
theorem smaller_inside [Finite ι] (t : Tubes handle Y u) (ho : IsOpen U)
    (s : drill handle Y u ⊆ U) :
    ∃ r : ι → ℝ, (∀ i, r i ∈ Ioo (0:ℝ) 1) ∧ drill handle Y (smaller u r) ⊆ U := by
  have b (i : ι) : MapsTo (u i) seam U := by
    intro z hz
    exact s (t.face_in_drill standard_shapes.handleCpt i
      ⟨z,standard_shapes.handleFace.ge hz,rfl⟩)
  choose r hr h using fun i => near_seam (t.emb i) ho (b i)
  refine ⟨r,hr,fun x hx => ?_⟩
  by_cases a : x ∈ ⋃ i, u i '' int4 handle
  · obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp a
    apply h i z (inside_subset hz)
    by_contra! k
    apply (mem_drill.mp hx).2 i
    rw [smaller,image_comp]
    have std := standard_handle SphereTopology.sphere_two
    exact ⟨z,(open_ball_iff std (hr i).1).mpr ⟨((handle_inside_iff std).mp hz).1,k⟩,rfl⟩
  exact s ⟨hx.1,a⟩

end SurgeryOrientation

/-- Filling a family of solid handles in a closed four-manifold preserves
orientability when the compact exterior embeds in an orientable interior. -/
theorem Tubes.orientable_of_exterior_embedding [Finite ι] (t : Tubes handle M.pts u)
    (c : M.Closed) (m : ManifoldDim 4 Y) (o : Orientable Y)
    (e : IsEmb f (drill handle M.pts u) (int4 Y)) : Orientable M.pts := by
  have cm := t.compact_drill c.1 standard_shapes.handleCpt
  have a := (t.exterior M.manifold standard_shapes.handleMan standard_shapes.handleCpt).1
  have sub : drill handle M.pts u ⊆ M.pts := drill_subset
  obtain ⟨g,hg⟩ := continue_germs a sub cm Subset.rfl
    (sub.trans (Body.int_eq_of_closed c).ge) e.maps
    (fun _ _ => ⟨univ,isOpen_univ,mem_univ _,by simpa using emb_region e⟩)
  have eq : EqOn g f (drill handle M.pts u) :=
    fun x hx => mem_of_mem_nhdsWithin hx (hg x hx).2
  obtain ⟨U,ho,s,b⟩ := Relative.Tube.near_embedding cm (e.congr eq).inj (fun _ hx => (hg _ hx).1)
  obtain ⟨r,hr,k⟩ := smaller_inside t ho s
  have incl : drill handle M.pts (smaller u r) ⊆ M.pts ∩ U := subset_inter drill_subset k
  exact of_smaller t M.manifold (Body.int_eq_of_closed c) hr
    (SurgeryOrientation.restrict m o (b.restrict incl (b.maps.mono_left incl)))

/-- Any subset represented in the standard sphere inherits its
orientation on the four-dimensional interior. -/
theorem orientable_in_sphere {X : Region} (h : IsEmb f X (sphere 4)) : Orientable X :=
  SurgeryOrientation.restrict
    (SphericalCharts.of_inside (by decide) (by decide) sphere4_interior) sphere_orientable h

namespace LinkData

variable (D : LinkData ι)

theorem exterior_orientable : Orientable D.X.pts :=
  orientable_in_sphere ((IsEmb.id _).restrict D.exterior_sub (fun _ hx => D.exterior_sub hx))

theorem interior_orientable : Orientable (int4 D.X.pts) := by
  have h : int4 D.X.pts ⊆ sphere 4 := inside_subset.trans D.exterior_sub
  exact orientable_in_sphere ((IsEmb.id _).restrict h (fun _ hx => h hx))

theorem complement_orientable : Orientable D.O.pts := by
  have h : D.O.pts ⊆ sphere 4 := D.Opts.le.trans sdiff_subset
  exact orientable_in_sphere ((IsEmb.id _).restrict h (fun _ hx => h hx))

theorem surgery_orientable [Finite ι] : Orientable D.Y.pts :=
  D.surgery.old.orientable_of_exterior_embedding D.closed
    (SphericalCharts.of_inside (by decide) (by decide) sphere4_interior) sphere_orientable
    (emb_target D.outside.toIsEmb (D.exterior_sub.trans sphere4_interior.ge))

end LinkData
end Brunnian
