module

public import Brunnian.StandardDisk.FaceCurve
public import Brunnian.StandardDisk.RadialDerivative
public import Brunnian.Partner.Models

/-!
# Neat smooth disks in the Euclidean four-ball

Inward curves in a face chart lift through the smooth inverse on the
disk image. Their nonzero radial derivative certifies transversality
to the ordinary round three-sphere.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Appendix Relative Set Function Topology Filter Manifold
open StandardSphere (pad trim pad_disk pad_boundary trim_pad pad_embedding)
open scoped ContDiff Manifold

/-- A smooth disk, properly embedded and transverse to the ambient boundary.
The parametrization extends as a smooth embedding to the full source plane. -/
structure NeatDisk where
  param : E 2 → E 4
  embedded : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ param
  maps : MapsTo param (closed 2) (closed 4)
  proper : ∀ x ∈ closed 2, param x ∈ Metric.sphere 0 1 ↔ x ∈ Metric.sphere 0 1
  transverse : Transverse param

variable {f : E 2 → E 4} {a : V → V} {X : Region}

theorem face_of_chart (ha : IsDiff a (disk 4) plus) : a '' sphere 3 = equator := by
  rw [← edge_disk 3,← boundary_plus standard_disks]
  exact ha.image_edge 4

theorem transverse_of_chart (hf : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (hm : MapsTo f (closed 2) (closed 4))
    (hp : MapsTo f (Metric.sphere 0 1) (Metric.sphere 0 1))
    (ha : IsDiff a (disk 4) plus)
    (d : FaceChart (a '' (pad 4 '' (f '' closed 2)))) :
    Transverse f := by
  let h4 : 4 ≤ 10 := by decide
  obtain ⟨A,hA,eA⟩ := ha.smooth.global_extension (closed_disk 4)
  obtain ⟨b,hb,left,_⟩ := ha.inverse_exists
  obtain ⟨C,hC,eC⟩ := hb.smooth.global_extension closed_plus
  obtain ⟨g,hg,hl⟩ := inverse_extension hf
  let r : V → E 2 := g ∘ trim h4 ∘ C
  let φ : E 4 → ℝ := fun y => A (pad 4 y) 2
  have sr : ContDiff ℝ ∞ r := hg.comp ((trim h4).contDiff.comp hC)
  have sφ : ContDiff ℝ ∞ φ := (contDiff_apply ℝ (fun _ : Fin 10 => ℝ) 2).comp
    (hA.comp (pad 4).contDiff)
  have zero (y : E 4) (hy : ‖y‖ = 1) : φ y = 0 := by
    have mem : pad 4 y ∈ sphere 3 := (pad_boundary (by decide : 3 < 10)).le
      (mem_image_of_mem _ (by rwa [Metric.mem_sphere,dist_zero_right]))
    have he := (face_of_chart ha).le (mem_image_of_mem a mem)
    unfold φ
    rw [eA (sphere_disk_subset 3 mem)]
    exact (equator_iff.mp he).2
  have key (y : E 2) (hy : y ∈ closed 2) : r (a (pad 4 (f y))) = y := by
    have mem := pad_mem h4 (hm hy)
    change g (trim h4 (C (a (pad 4 (f y))))) = y
    rw [eC (ha.maps mem),left mem,trim_pad,hl hy]
  intro x hx
  have xc := Metric.sphere_subset_closedBall hx
  have face : pad 4 (f x) ∈ sphere 3 := (pad_boundary (by decide : 3 < 10)).le
    (mem_image_of_mem _ (hp hx))
  obtain ⟨v,c,hc,hv,v0,ev⟩ := d.inward
    ⟨mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem f xc)),
      (face_of_chart ha).le (mem_image_of_mem _ face)⟩
  have norm : ‖f x‖ = 1 := by
    have t := hp hx
    rwa [Metric.mem_sphere,dist_zero_right] at t
  refine transverse_of_curve (hf.contMDiff.contDiff.differentiable (by simp) x) norm
    (sφ.differentiable (by simp) (f x)) zero
    ((sr.differentiable (by simp) _).comp 0 hv)
    (by rw [comp_apply,v0,key x xc]) hc.ne' ?_
  filter_upwards [ev] with t ht
  obtain ⟨_,⟨_,⟨y,hy,rfl⟩,rfl⟩,eq⟩ := ht.1
  rw [comp_apply,← eq,key y hy]
  unfold φ
  rw [eA (pad_mem h4 (hm hy)),eq,ht.2]

theorem recover_neat_disk (sub : X ⊆ disk 4) (disk : Diffeomorphic (Brunnian.disk 2) X)
    (edge : Brunnian.edge 2 X = X ∩ sphere 3) (ha : IsDiff a (Brunnian.disk 4) plus)
    (chart : FaceChart (a '' X)) :
    ∃ d : NeatDisk, pad 4 '' (d.param '' closed 2) = X := by
  obtain ⟨u,hu⟩ := disk
  have em := hu.toIsEmb.restrict Subset.rfl (show MapsTo u (Brunnian.disk 2) (Brunnian.disk 4)
    from fun _ hx => sub (hu.maps hx))
  obtain ⟨f,hf,hm,hD,hS⟩ := recover_embedding (by decide : 1 < 10) (by decide : 4 ≤ 10) em
  rw [hu.image] at hD
  have face : u '' sphere 1 = X ∩ sphere 3 := by
    rw [← edge_disk 1,hu.image_edge,edge]
  have image : f '' Metric.sphere 0 1 = (f '' closed 2) ∩ Metric.sphere 0 1 := by
    apply (pad_embedding (by decide : 4 ≤ 10)).injective.image_injective
    rw [image_inter (pad_embedding (by decide : 4 ≤ 10)).injective,hD,
      pad_boundary (by decide : 3 < 10),hS,face]
  have proper (x : E 2) (hx : x ∈ closed 2) :
      f x ∈ Metric.sphere 0 1 ↔ x ∈ Metric.sphere 0 1 := by
    rw [← hf.isEmbedding.injective.mem_set_image (a := x) (s := Metric.sphere 0 1),image]
    exact (and_iff_right (mem_image_of_mem f hx)).symm
  have d : FaceChart (a '' (pad 4 '' (f '' closed 2))) := hD.symm ▸ chart
  have hp : MapsTo f (Metric.sphere 0 1) (Metric.sphere 0 1) :=
    fun x hx => (proper x (Metric.sphere_subset_closedBall hx)).mpr hx
  exact ⟨⟨f,hf,hm,proper,transverse_of_chart hf hm hp ha d⟩,hD⟩

end Brunnian.StandardDisk
