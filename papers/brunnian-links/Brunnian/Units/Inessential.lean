module

public import Brunnian.Geometry.PuncturedSphere
public import Brunnian.Partner.Models
public import Brunnian.Partner.OpenHandle
public import Brunnian.Units.Tubed

/-!
# Inessential embeddings at the start of Section 2

An arbitrary chosen point on the knot suffices. Stereographic projection
followed by the radial diffeomorphism onto the open ball even embeds the
whole open complement. Contractibility of the closed disk applies to
every embedding and every basing.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function SphericalCharts

theorem Emb.trivial_into_disk {a n : ℕ} {X : Body a} {D : Body n}
    (hD : D.pts = disk n) (e : Emb X D) : e.π = 1 := by
  let _ : ContractibleSpace D.pts := by rw [hD]; exact disk_contractible n
  let _ : Subsingleton D.π := inferInstanceAs (Subsingleton (FundamentalGroup D.pts D.base))
  exact MonoidHom.ext fun _ => Subsingleton.elim _ _

theorem Emb.inessential_into_disk {a n : ℕ} {X : Body a} {D : Body n}
    (hD : D.pts = disk n) (e : Emb X D) : ¬ e.Essential := by
  rintro ⟨x,hx⟩
  exact hx (DFunLike.congr_fun (e.trivial_into_disk hD) x)

theorem punctured_sphere_open_disk {n : ℕ} (hn : n < 10) {p : V} (hp : p ∈ sphere n) :
    Diffeomorphic (sphere n \ {p}) (inside n (disk n)) :=
  (punctured_sphere hn hp).trans ⟨_,DiskChart.diff n⟩

namespace KnotUnits.Tubed

variable {X : Four} (K : Tubed X)

theorem knot_nonempty : K.knot.Nonempty := by
  obtain ⟨b,_,e⟩ := Stereo.belt_bounds
  have z : south 2 ∈ sphere 2 := south_mem 2
  exact ⟨K.tube (b (south 2)),_,e.le ⟨_,z,rfl⟩,rfl⟩

theorem exterior_in_complement : K.ext.pts ⊆ K.complement := by
  rw [K.extPts]
  exact sdiff_subset_sdiff_right (image_mono standard_shapes.beltInt)

theorem into_open_ball (hX : X.pts = sphere 4) {p : V} (hp : p ∈ K.knot) :
    ∃ f, IsDiff f (X.pts \ {p}) (int4 (disk 4)) ∧
      IsEmb f K.complement (int4 (disk 4)) ∧ IsEmb f K.ext.pts (int4 (disk 4)) := by
  have h : Diffeomorphic (X.pts \ {p}) (int4 (disk 4)) := by
    rw [hX]
    exact punctured_sphere_open_disk (by decide) (hX.le (K.knot_subset hp))
  obtain ⟨f,hf⟩ := h
  have s : K.complement ⊆ X.pts \ {p} := sdiff_subset_sdiff_right (singleton_subset_iff.mpr hp)
  exact ⟨f,hf,hf.toIsEmb.restrict s (hf.maps.mono_left s),
    hf.toIsEmb.restrict (K.exterior_in_complement.trans s)
      (hf.maps.mono_left (K.exterior_in_complement.trans s))⟩

/-- Every smooth two-knot exterior embeds in the ball, but no such
embedding is essential. -/
theorem inessential_disk (hX : X.pts = sphere 4) :
    ∃ D : Four, D.pts = disk 4 ∧
      (∃ e : Emb K.ext D, MapsTo e.f K.ext.pts (int4 D.pts)) ∧
      ∀ e : Emb K.ext D, e.π = 1 ∧ ¬ e.Essential := by
  obtain ⟨D,hD⟩ := standard_disks.model
  obtain ⟨p,hp⟩ := K.knot_nonempty
  obtain ⟨f,_,_,hf⟩ := K.into_open_ball hX hp
  have h : IsEmb f K.ext.pts (int4 D.pts) := hD.symm ▸ hf
  let e := Emb.ofMap K.ext D (h.restrict Subset.rfl (h.maps.mono_right inside_subset))
  exact ⟨D,hD,⟨e,h.maps⟩,fun u => ⟨u.trivial_into_disk hD,u.inessential_into_disk hD⟩⟩

end KnotUnits.Tubed
end Brunnian
