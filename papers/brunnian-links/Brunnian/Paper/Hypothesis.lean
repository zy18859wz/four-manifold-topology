module

public import Brunnian.Satellite.Definition
public import Brunnian.Topological.Circle
public import Brunnian.Library.Knots

/-!
# Hypothesis (1.1) for an arbitrary embedding

The existence input in the introduction is stated using a tube.
Here we remove that choice completely. We also treat the literal
complement and arbitrary points for its fundamental group.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits Library

/-- The open-complement form of (1.1) for a given subset. -/
def OpenCompanion (L : Region) : Prop :=
  (∃ x : ↥(sphere 4 \ L), Nonempty (FundamentalGroup ↥(sphere 4 \ L) x ≃* Zed)) ∧
    ¬ Diffeomorphic (sphere 4 \ L) cylinder

/-- The same external existence statement without any product coordinates. -/
def EmbeddedCompanionExists : Prop :=
  ∃ e, IsEmb e (sphere 2) (sphere 4) ∧ OpenCompanion (e '' sphere 2)

variable {X Y : Four} {K : Tubed X} {J : Tubed Y}

theorem KnotUnits.Tubed.open_group (K : Tubed X) (hx : X.pts = sphere 4) :
    Nonempty ↥(sphere 4 \ K.knot) ∧
      ∀ x : ↥(sphere 4 \ K.knot), Nonempty (K.ext.π ≃* FundamentalGroup ↥(sphere 4 \ K.knot) x) := by
  obtain ⟨O,eq,_,⟨j⟩⟩ := K.open_equivalence standard_round_inputs.capFace
    (standard_round_inputs.closed hx)
  rw [Tubed.complement,hx] at eq
  rw [← eq]
  exact ⟨⟨O.base⟩,fun x =>
    ⟨j.trans (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected O.base x)⟩⟩

theorem hypothesis_iff_open (t : TubularUniqueness cap belt) (hx : X.pts = sphere 4) :
    Hypothesis11 K ↔ OpenCompanion K.knot := by
  obtain ⟨⟨x⟩,b⟩ := K.open_group hx
  have d := K.complement_interior (standard_absorb (TubularUniqueness.spheres t))
    standard_round_inputs.capFace (standard_round_inputs.closed hx)
  rw [Tubed.complement,hx] at d
  constructor
  · rintro ⟨_,⟨e⟩,no⟩
    exact ⟨⟨x,⟨(b x).some.symm.trans e⟩⟩,fun h => no (d.symm.trans h)⟩
  · rintro ⟨⟨y,⟨e⟩⟩,no⟩
    exact ⟨hx,⟨(b y).some.trans e⟩,fun h => no (d.trans h)⟩

theorem Hypothesis11.change_tubes (t : TubularUniqueness cap belt) (h : Hypothesis11 K)
    (hy : Y.pts = sphere 4) (same : K.knot = J.knot) : Hypothesis11 J := by
  rw [hypothesis_iff_open t hy,← same]
  exact (hypothesis_iff_open t h.1).mp h

namespace Paper

/-- A point of the open complement can be chosen before or after choosing
a tube. Every tube on the same unparametrized knot gives the same test. -/
theorem companion_iff_embedding (t : Surfaces) (r : SmoothReplacement) :
    CompanionExists ↔ EmbeddedCompanionExists := by
  constructor
  · rintro ⟨X,M,h⟩
    have e : IsEmb (M.tube ∘ Stereo.span) (sphere 2) (sphere 4) := by
      rw [← h.1]
      exact M.emb.comp (Partner.emb_target
        (Stereo.span_emb.on_image (sphere_disk_subset 2) Stereo.span_image).toIsEmb belt_subset_cap)
    refine ⟨_,e,?_⟩
    rw [image_comp,Stereo.span_image]
    exact (hypothesis_iff_open t.tubes h.1).mp h
  · rintro ⟨e,he,h⟩
    obtain ⟨X,hx,_⟩ := standard_round_inputs.sphereModel
    obtain ⟨M,m⟩ := tube_of_embedding (t.links r) standard_round_inputs hx he
    refine ⟨X,M,?_⟩
    rwa [hypothesis_iff_open t.tubes hx,knot_of_coordinates m]

/-- The parametrization is retained when coordinates are chosen. -/
theorem companion_coordinates (t : Surfaces) (r : SmoothReplacement) {e : V → V}
    (he : IsEmb e (sphere 2) (sphere 4)) (hx : X.pts = sphere 4)
    (h : OpenCompanion (e '' sphere 2)) :
    ∃ M : Tubed X, EqOn (M.tube ∘ Stereo.span) e (sphere 2) ∧ Hypothesis11 M := by
  obtain ⟨M,m⟩ := tube_of_embedding (t.links r) standard_round_inputs hx he
  refine ⟨M,m,?_⟩
  rwa [hypothesis_iff_open t.tubes hx,knot_of_coordinates m]

end Paper
end Brunnian
