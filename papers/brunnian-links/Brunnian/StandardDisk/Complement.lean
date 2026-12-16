module

public import Brunnian.StandardDisk.Link
public import Brunnian.Relative.Models

/-!
# Open complements as Mathlib manifolds

The open complement has the literal subspace topology on an open
subset of Euclidean four-space, with the induced smooth structure.
A relative topological isotopy gives a homeomorphism on this domain.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function Topology TopologicalSpace Manifold
open Appendix (E)
open StandardSphere (pad pad_embedding)
open scoped ContDiff Manifold

variable {m k : ℕ}

namespace Link

/-- The open complement in the interior of the closed ball. -/
def domain (L : Link m) : Opens (E 4) :=
  ⟨Metric.ball 0 1 \ Subtype.val '' L.support,Metric.isOpen_ball.sdiff L.support_val_closed⟩

theorem domain_image (L : Link m) :
    pad 4 '' (L.domain : Set (E 4)) = Relative.openDisks L.coordinates := by
  change pad 4 '' (Metric.ball 0 1 \ Subtype.val '' L.support) = _
  rw [image_sdiff (pad_embedding (by decide : 4 ≤ 10)).injective,open_image (by decide : 4 ≤ 10),
    ← image_comp,Relative.openDisks,L.coordinates_support]
  rfl

def complementModel (L : Link m) :
    Euclidean.Realization (𝓡 4) L.domain (Relative.openDisks L.coordinates) :=
  { openModel (by decide : 4 ≤ 10) L.domain with
    image := (openModel (by decide : 4 ≤ 10) L.domain).image.trans L.domain_image }

theorem complementModel_apply (L : Link m) (x : L.domain) :
    L.complementModel.c x = pad 4 x.val := rfl

theorem complement_diff_iff (L : Link m) (K : Link k) :
    Diffeomorphic (Relative.openDisks L.coordinates) (Relative.openDisks K.coordinates) ↔
      Nonempty (L.domain ≃ₘ⟮𝓡 4,𝓡 4⟯ K.domain) :=
  L.complementModel.diffeomorphic_iff K.complementModel

theorem complement_homeo_iff (L : Link m) (K : Link k) :
    Homeomorphic (Relative.openDisks L.coordinates) (Relative.openDisks K.coordinates) ↔
      Nonempty (L.domain ≃ₜ K.domain) :=
  L.complementModel.homeomorphic_iff K.complementModel

end Link

theorem inside_ball : int4 (disk 4) = disk 4 \ sphere 3 := by
  rw [← edge_disk 3,edge]
  exact Set.ext fun _ => ⟨fun h => ⟨inside_subset h,fun p => p.2 h⟩,by
    rintro ⟨hx,hn⟩
    by_contra h
    exact hn ⟨hx,h⟩⟩

variable {L U : Link m} {s : Bool}

/-- The time-one map itself restricts to a homeomorphism of the open domains. -/
theorem complement_homeo (h : Isotopic s (face 4) L.component U.component) :
    ∃ e : L.domain ≃ₜ U.domain, ∃ J : AmbientMotion s 4,
      J.Fixes (face 4) ∧ (∀ i, J.atTime 1 '' L.component i = U.component i) ∧
      ∀ x : L.domain, (e x).val = (J.atTime 1 ⟨x.val,Metric.ball_subset_closedBall x.property.1⟩).val := by
  obtain ⟨J,fix,hJ⟩ := h
  have map (K : Link m) (x : K.domain) :
      (⟨x.val,Metric.ball_subset_closedBall x.property.1⟩ : B 4) ∈ (face 4)ᶜ ∩ K.supportᶜ := by
    refine ⟨fun hx => ?_,fun hx => x.property.2 ⟨_,hx,rfl⟩⟩
    exact (Metric.mem_ball.mp x.property.1).ne (Metric.mem_sphere.mp hx)
  have hs : J.atTime 1 '' L.support = U.support := by
    unfold Link.support
    rw [image_iUnion]
    exact iUnion_congr hJ
  have hf : J.atTime 1 '' face 4 = face 4 :=
    (image_congr (show EqOn (J.atTime 1) id (face 4) from fix 1)).trans (image_id _)
  have key (K : Link m) (x : B 4) :
      x ∈ (face 4)ᶜ ∩ K.supportᶜ ↔ x.val ∈ K.domain := by
    change (x.val ∉ Metric.sphere (0 : E 4) 1 ∧ x ∉ K.support) ↔
      x.val ∈ Metric.ball 0 1 ∧ x.val ∉ Subtype.val '' K.support
    rw [Subtype.val_injective.mem_set_image,Metric.mem_sphere,Metric.mem_ball]
    exact and_congr ⟨fun h => lt_of_le_of_ne (Metric.mem_closedBall.mp x.property) h,
      fun h => h.ne⟩ Iff.rfl
  have im : J.atTime 1 '' ((face 4)ᶜ ∩ L.supportᶜ) = (face 4)ᶜ ∩ U.supportᶜ := by
    rw [image_inter (J.atTime 1).injective,(J.atTime 1).image_compl,
      (J.atTime 1).image_compl,hf,hs]
  let embed (K : Link m) (x : K.domain) : B 4 :=
    ⟨x.val,Metric.ball_subset_closedBall x.property.1⟩
  have ce (K : Link m) : Continuous (embed K) := continuous_subtype_val.subtype_mk _
  have src (x : L.domain) : (J.atTime 1 (embed L x)).val ∈ U.domain :=
    (key _ _).mp (im.le (mem_image_of_mem _ (map L x)))
  have dst (x : U.domain) : ((J.atTime 1).symm (embed U x)).val ∈ L.domain := by
    apply (key _ _).mp
    apply (J.atTime 1).injective.mem_set_image.mp
    rw [(J.atTime 1).apply_symm_apply,im]
    exact map U x
  exact ⟨⟨⟨fun x => ⟨_,src x⟩,fun x => ⟨_,dst x⟩,
      fun x => Subtype.ext (congrArg (Subtype.val : B 4 → E 4)
        ((J.atTime 1).symm_apply_apply (embed L x))),
      fun x => Subtype.ext (congrArg (Subtype.val : B 4 → E 4)
        ((J.atTime 1).apply_symm_apply (embed U x)))⟩,
    (continuous_subtype_val.comp ((J.atTime 1).continuous.comp (ce L))).subtype_mk _,
    (continuous_subtype_val.comp ((J.atTime 1).symm.continuous.comp (ce U))).subtype_mk _⟩,
    J,fix,hJ,fun _ => rfl⟩

end Brunnian.StandardDisk
