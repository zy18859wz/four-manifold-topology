module

public import Brunnian.Germs.TestDisk

/-!
# The orientation of the satellite gluing

For an embedding of a connected four-dimensional piece of the round
sphere back into that sphere, the ambient-isotopy test is equivalent to
preserving the sign on any prescribed coordinate disk. The test uses the
orientation on the two copies of the sphere consistently and allows an
arbitrary choice of that orientation.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Germs Disks KnotUnits

variable {W : Region} {f a : V → V}

theorem PositiveGerm.volume (h : PositiveGerm f W)
    (d : Parametrized) (body : ∃ Y : Four, Y.pts = W)
    (sub : W ⊆ sphere 4) (hf : IsEmb f W (sphere 4))
    (Ω : Orientation (sphere 4)) (ha : IsEmb a (disk 4) W) :
    0 < diskVolume Ω a * diskVolume Ω (f ∘ a) := by
  obtain ⟨X,hX,_⟩ := standard_round_inputs.sphereModel
  obtain ⟨Y,rfl⟩ := body
  have p := common_volume (X := X) (k := id) (l := f) (c := a) d Y
  rw [hX] at p
  exact p (IsEmb.incl sub) hf h Ω ha

theorem PositiveGerm.of_volume (d : Parametrized)
    (sub : W ⊆ sphere 4) (hf : IsEmb f W (sphere 4))
    (Ω : Orientation (sphere 4)) (ha : IsEmb a (disk 4) W)
    (p : 0 < diskVolume Ω a * diskVolume Ω (f ∘ a)) :
    PositiveGerm f W := by
  obtain ⟨X,hX,c⟩ := standard_round_inputs.sphereModel
  have q := ordered (X := X) d (by decide)
    (a := fun _ : Unit => a) (b := fun _ : Unit => f ∘ a)
  rw [Body.int_eq_of_closed c,hX] at q
  obtain ⟨_,_,_,H,e⟩ := q (system_one (Partner.emb_target ha sub))
    (system_one (hf.comp ha)) (fun _ => ⟨Ω.volume,Ω.continuous,Ω.nonzero,p⟩)
  exact ⟨a,H.relax (empty_subset _),ha,e ()⟩

/-- Compare the signed volume of every ordered coordinate frame and
its image, using the same ambient orientation on both sides. -/
def PreservesSphereOrientation (f : V → V) (W : Region) : Prop :=
  ∀ Ω : Orientation (sphere 4), ∀ a, IsEmb a (disk 4) W →
    0 < diskVolume Ω a * diskVolume Ω (f ∘ a)

theorem PositiveGerm.preserves (h : PositiveGerm f W)
    (d : Parametrized) (body : ∃ Y : Four, Y.pts = W)
    (sub : W ⊆ sphere 4) (hf : IsEmb f W (sphere 4)) :
    PreservesSphereOrientation f W :=
  fun Ω _ ha => h.volume d body sub hf Ω ha

theorem cap_domain (h : Diffeomorphic cap W) : ∃ Y : Four, Y.pts = W := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨B,e⟩ := model_cap
  have pc : IsPathConnected cap := by
    rw [← e]
    exact isPathConnected_iff_pathConnectedSpace.mpr B.pc
  exact body_of_path (hg.manifoldDim standard_shapes.capMan)
    (hg.image ▸ pc.image' hg.smooth.continuousOn)

namespace Satellite

variable {ι : Type} {M : Four} {K : Tubed M} {w : FreeGroup ι} {U D : LinkData ι}
    (S : Satellite K w U D)

theorem exterior_body : ∃ Y : Four, Y.pts = sphere 4 \ S.t '' int4 handle := by
  exact cap_domain ((show Diffeomorphic cap (K.tube '' cap) from
    ⟨K.tube,K.emb.onto_image⟩).trans (Diffeomorphic.symm ⟨S.f,S.identify⟩))

/-- The test disk and orientation can be chosen after the construction. -/
theorem positive_iff_volume (d : Parametrized) (Ω : Orientation (sphere 4))
    (ha : IsEmb a (disk 4) (sphere 4 \ S.t '' int4 handle)) :
    S.Positive ↔ 0 < diskVolume Ω a * diskVolume Ω (S.f ∘ a) :=
  ⟨fun h => PositiveGerm.volume h d S.exterior_body sdiff_subset S.to_sphere Ω ha,
    PositiveGerm.of_volume d sdiff_subset S.to_sphere Ω ha⟩

/-- Evaluate the derivative at the center of any full-dimensional
test disk in the axis exterior. -/
def PreservesOrientation : Prop :=
  PreservesSphereOrientation S.f (sphere 4 \ S.t '' int4 handle)

theorem positive_iff_preserves (d : Parametrized) : S.Positive ↔ S.PreservesOrientation := by
  refine ⟨fun h Ω _ ha => (S.positive_iff_volume d Ω ha).mp h,fun h => ?_⟩
  obtain ⟨Ω⟩ := SurgeryOrientation.sphere_orientable
  obtain ⟨g,hg,_⟩ := S.identify.inverse_exists
  have k := hg.toIsEmb.comp (K.emb.onto_image.toIsEmb.comp NormalChart.small_emb)
  exact (S.positive_iff_volume d Ω k).mpr (h Ω _ k)

end Satellite
end Brunnian
