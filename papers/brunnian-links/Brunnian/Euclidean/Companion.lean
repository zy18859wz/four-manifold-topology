module

public import Brunnian.Euclidean.Cylinder
public import Brunnian.Paper.Hypothesis
public import Brunnian.Paper.SectionTwo

/-!
# The open-complement hypothesis on a Mathlib sphere embedding

The complement is the actual open subset of the standard four-sphere,
with its induced charts. Both manifolds in the diffeomorphism test use
Mathlib's smooth structures, including the product structure on the
right. The comparison keeps the map of the two-sphere pointwise.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set Topology TopologicalSpace Manifold Appendix StandardSphere
open scoped Manifold ContDiff

namespace Euclidean
variable {e : S 2 → S 4} {a : V → V}

def outside (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e) : Opens (S 4) :=
  ⟨(range e)ᶜ,(isCompact_range he.isEmbedding.continuous).isClosed.isOpen_compl⟩

def outsideModel (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e) :
    Realization (𝓡 4) (outside he) (sphere 4 \ point '' range e) :=
  { openSphere (by decide : 4 < 10) (outside he) with
    image := (openSphere (by decide : 4 < 10) (outside he)).image.trans
      (complement_image (by decide) _) }

theorem outside_apply (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e) (x : outside he) :
    ((outsideModel he).homeo x).val = point x.val := rfl

/-- The open version of the two conditions in (1.1). -/
def Companion (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e) : Prop :=
  (∃ x : outside he,
    Nonempty (FundamentalGroup (outside he) x ≃* Multiplicative ℤ)) ∧
    ¬ Nonempty (outside he ≃ₘ⟮𝓡 4, (𝓡 1).prod 𝓘(ℝ,E 3)⟯ (S 1 × E 3))

theorem outside_diff_iff (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e)
    (c : ∀ x, a (point x) = point (e x)) :
    Diffeomorphic (sphere 4 \ a '' sphere 2) cylinder ↔
      Nonempty (outside he ≃ₘ⟮𝓡 4,cylinderModel⟯ Cylinder) := by
  rw [StandardSphere.range_eq (by decide) c]
  exact (outsideModel he).diffeomorphic_iff Cylinder.realization

theorem companion_iff (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e)
    (c : ∀ x, a (point x) = point (e x)) :
    Companion he ↔ OpenCompanion (a '' sphere 2) := by
  rw [Companion,OpenCompanion,outside_diff_iff he c,StandardSphere.range_eq (by decide) c]
  refine and_congr ?_ Iff.rfl
  let h := (outsideModel he).homeo
  constructor
  · rintro ⟨x,⟨u⟩⟩
    exact ⟨h x,⟨(induced h x).symm.trans u⟩⟩
  · rintro ⟨x,⟨u⟩⟩
    exact ⟨h.symm x,⟨(induced h.symm x).symm.trans u⟩⟩

def CompanionExists : Prop :=
  ∃ (e : S 2 → S 4) (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e), Companion he

theorem exists_iff : Euclidean.CompanionExists ↔ EmbeddedCompanionExists := by
  constructor
  · rintro ⟨e,he,u⟩
    have h := express_apply (by decide : 2 < 10) e
    exact ⟨_,(emb_iff (by decide) (by decide) h).mp he,(companion_iff he h).mp u⟩
  · rintro ⟨a,ha,u⟩
    obtain ⟨e,he,c⟩ := (embedding_iff (by decide) (by decide)).mp ha
    exact ⟨e,he,(companion_iff he c).mpr u⟩

end Euclidean

namespace Paper
open KnotUnits Library

theorem companion_iff_mathlib (t : Surfaces) (r : SmoothReplacement) :
    Brunnian.CompanionExists ↔ Euclidean.CompanionExists :=
  (companion_iff_embedding t r).trans Euclidean.exists_iff.symm

theorem theorem_2_4_mathlib (t : Surfaces) (p : PairGeometry) {e : S 2 → S 4}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e) :
    (∃ (M : Four) (K : Tubed M), M.pts = sphere 4 ∧
      (∀ x : S 2, K.tube (Stereo.span (point x)) = point (e x)) ∧ HasInverse K) ↔
    Nonempty (Euclidean.outside he ≃ₘ⟮𝓡 4,(𝓡 1).prod 𝓘(ℝ,E 3)⟯ (S 1 × E 3)) := by
  have c := express_apply (by decide : 2 < 10) e
  have ha := (emb_iff (by decide) (by decide) c).mp he
  have u := (theorem_2_4_embedding t p ha).trans (Euclidean.outside_diff_iff he c)
  refine Iff.trans ?_ u
  constructor
  · rintro ⟨M,K,eq,h,r⟩
    refine ⟨M,K,eq,?_,r⟩
    intro z hz
    obtain ⟨x,rfl⟩ := (Euclidean.round (by decide : 2 < 10)).onto hz
    exact (h x).trans (c x).symm
  · rintro ⟨M,K,eq,h,r⟩
    exact ⟨M,K,eq,fun x => (h (point_mem (by decide) x)).trans (c x),r⟩

end Paper
end Brunnian
