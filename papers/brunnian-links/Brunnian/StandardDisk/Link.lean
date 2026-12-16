module

public import Brunnian.StandardDisk.Neat
public import Brunnian.StandardDisk.Motion

/-!
# Disk links in the Euclidean four-ball

Each component has a smooth embedding of the whole plane as its
parametrization. Its closed disk image lies in the closed four-ball,
with the boundary circle on the ambient boundary.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Appendix (E)
open Set Function Topology Manifold
open StandardSphere (pad pad_disk pad_boundary trim trim_pad)
open scoped ContDiff Manifold

namespace NeatDisk

variable (d : NeatDisk)

def image : Set (B 4) := Subtype.val ⁻¹' (d.param '' closed 2)

theorem image_val : Subtype.val '' d.image = d.param '' closed 2 := by
  rw [image,image_preimage_eq_inter_range,Subtype.range_coe,
    inter_eq_left.mpr d.maps.image_subset]

theorem image_face :
    Subtype.val '' (d.image ∩ face 4) = d.param '' Metric.sphere 0 1 := by
  ext y
  constructor
  · rintro ⟨x,⟨⟨v,hv,e⟩,hx⟩,rfl⟩
    exact ⟨v,(d.proper v hv).mp (e.symm ▸ hx),e⟩
  · rintro ⟨x,hx,rfl⟩
    have hx' := Metric.sphere_subset_closedBall hx
    exact ⟨⟨_,d.maps hx'⟩,⟨⟨x,hx',rfl⟩,(d.proper _ hx').mpr hx⟩,rfl⟩

theorem coordinates : point '' d.image = pad 4 '' (d.param '' closed 2) := by
  rw [← d.image_val,← image_comp]
  rfl

theorem image_compact : IsCompact (d.param '' closed 2) :=
  (isCompact_closedBall _ _).image d.embedded.contMDiff.continuous

theorem image_closed : IsClosed d.image :=
  d.image_compact.isClosed.preimage continuous_subtype_val

theorem coordinate_embedding :
    ∃ a, IsEmb a (disk 2) (disk 4) ∧
      a '' disk 2 = point '' d.image ∧ a '' sphere 1 = point '' (d.image ∩ face 4) := by
  let hn : 2 ≤ 10 := by decide
  let a := pad 4 ∘ d.param ∘ trim hn
  have im (U : Set (E 2)) : a '' (pad 2 '' U) = pad 4 '' (d.param '' U) := by
    rw [← image_comp,← image_comp]
    exact image_congr fun x _ => by simp [a]
  refine ⟨a,realize_embedding hn (by decide) d.embedded d.maps,?_,?_⟩
  · rw [d.coordinates,← pad_disk hn]
    exact im _
  · rw [← pad_boundary (by decide : 1 < 10),im,← d.image_face,← image_comp]
    rfl

end NeatDisk

/-- A finite ordered collection of pairwise disjoint neat disks. -/
structure Link (m : ℕ) where
  disk : Fin m → NeatDisk
  disjoint : Pairwise fun i j => Disjoint (disk i).image (disk j).image

namespace Link

variable {m k : ℕ} (L : Link m)

def component (i : Fin m) := (L.disk i).image

def support := ⋃ i, L.component i

def coordinates := marks L.component

def boundary (i : Fin m) : Set (B 4) := L.component i ∩ face 4

theorem coordinates_subset (i : Fin m) : L.coordinates i ⊆ Brunnian.disk 4 :=
  image_subset (by decide) _

theorem coordinates_support : (⋃ i, L.coordinates i) = point '' L.support :=
  image_iUnion.symm

theorem coordinates_disjoint : Pairwise fun i j => Disjoint (L.coordinates i) (L.coordinates j) :=
  fun _ _ h => (disjoint_image_iff (point_inj (by decide : 4 ≤ 10))).mpr (L.disjoint h)

theorem coordinates_boundary (i : Fin m) :
    point '' L.boundary i = L.coordinates i ∩ sphere 3 := by
  rw [boundary,image_inter (point_inj (by decide : 4 ≤ 10)),face_image (by decide : 3 < 10)]
  rfl

theorem support_closed : IsClosed L.support :=
  isClosed_iUnion_of_finite fun i => (L.disk i).image_closed

theorem support_val_closed : IsClosed (Subtype.val '' L.support) := by
  rw [support,image_iUnion]
  apply isClosed_iUnion_of_finite
  intro i
  change IsClosed (Subtype.val '' (L.disk i).image)
  rw [(L.disk i).image_val]
  exact (L.disk i).image_compact.isClosed

/-- An injection selects any ordered sublink. -/
def select (e : Fin k ↪ Fin m) : Link k where
  disk := L.disk ∘ e
  disjoint _ _ h := L.disjoint (e.injective.ne h)

theorem select_support (e : Fin k ↪ Fin m) (he : Surjective e) :
    (L.select e).support = L.support := he.iUnion_comp L.component

theorem pair_diff_iff (K : Link k) :
    (∃ e : B 4 ≃ₜ B 4, Diffeomorphism e ∧ e '' L.support = K.support) ↔
      Brunnian.PairDiff (Brunnian.disk 4) L.coordinates K.coordinates :=
  pair_iff (by decide) L.component K.component

theorem isotopic_iff (s : Bool) (K : Link m) :
    (∃ J : AmbientMotion s 4, J.Fixes (face 4) ∧
      ∀ i, J.atTime 1 '' L.component i = K.component i) ↔
    Brunnian.Isotopic s (Brunnian.disk 4) (sphere 3) L.coordinates K.coordinates :=
  relative_iff (by decide : 3 < 10) L.component K.component

theorem sublink_iff (s : Bool) (K : Link m) (A : Set (Fin m)) :
    (∃ J : AmbientMotion s 4, J.Fixes (face 4) ∧
      ∀ i ∈ A, J.atTime 1 '' L.component i = K.component i) ↔
    Brunnian.Isotopic s (Brunnian.disk 4) (sphere 3) (fun i : A => L.coordinates i)
      (fun i : A => K.coordinates i) := by
  have h := relative_iff (s := s) (by decide : 3 < 10)
    (fun i : A => L.component i) (fun i : A => K.component i)
  unfold Isotopic at h
  simp only [Subtype.forall] at h
  exact h

end Link

variable {m : ℕ} {X : Fin m → Region}

/-- Recover all the prescribed images, including their actual Euclidean
transversality to the boundary sphere. -/
theorem recover_link (h : Relative.DiskLink X) :
    ∃ L : Link m, L.coordinates = X := by
  obtain ⟨a,ha,charts⟩ := h.neat
  choose d hd using fun i => recover_neat_disk (h.subset i) (h.disks i)
    (h.boundary i) ha (charts.chart i).some
  have e (i : Fin m) : point '' (d i).image = X i := (d i).coordinates.trans (hd i)
  refine ⟨⟨d,?_⟩,funext e⟩
  intro i j hij
  apply (disjoint_image_iff (point_inj (by decide : 4 ≤ 10))).mp
  rw [e,e]
  exact h.disjoint hij

end Brunnian.StandardDisk
