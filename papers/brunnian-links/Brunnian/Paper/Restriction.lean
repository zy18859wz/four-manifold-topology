module

public import Brunnian.Geometry.SphereTopology
public import Brunnian.Background.Circles
public import Brunnian.Background.Extension
public import Brunnian.Background.Orientation
public import Brunnian.Background.Products
public import Brunnian.Background.Surgery
public import Brunnian.Background.VanKampen
public import Brunnian.Branched.Classify
public import Brunnian.Cyclic.Choices
public import Brunnian.Homology.Image
public import Brunnian.Partner.Smoothing

/-!
# Definition 4.2 and Lemma 4.3 in singular homology

No marked link, Hall input, classification of doubles, or hypothesis on
exotic two-knots is used for the restriction theorem.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function

/-- The classical results used for surgery in a pulled-back cyclic cover. -/
structure Library.Restriction : Prop where
  vk : CollaredVanKampen
  replace : SmoothReplacement
  trans : Curve.RelativeTransversality
  extend : SupportedExtension
  tubes : TubularUniqueness handle (sphere 1)
  germ : SupportedBoundaryGerm
  whitney : Classifying.Whitney
  circles : CircleNeighborhoods

theorem Library.Restriction.pullback (p : Library.Restriction) : PullbackInputs :=
  ⟨Classifying.coverInputs p.whitney, fun i => i.maps_inside, fun q => q.localDiff.orient,
   standard_surgery SphereTopology.sphere_two (standard_excision p.vk) (standard_surgery_existence p.replace),
   capExtension (standard_attachment p.germ), standard_realize p.trans p.circles,
   CompactTubeMotion.motion (standard_motion p.trans (SupportedExtension.isotopy p.extend) p.tubes)
     (standard_handle SphereTopology.sphere_two)⟩

namespace Paper

variable {M N : Four}

/-- The image under a diffeomorphism agrees for any two natural
degree-one Hurewicz identifications. -/
theorem invariant (H G : FirstHurewicz) (j : Emb M N) (hj : IsDiff j.f M.pts N.pts) :
    Integral.push j (Integral.cyclic H M) = Integral.cyclic G N :=
  (Integral.image H j hj).trans (Integral.cyclic_independent H G N)

/-- Literal set inclusion under the homology isomorphism, in the
contravariant direction. -/
theorem lemma_4_3 (p : Library.Restriction) (H : FirstHurewicz) (j : Emb M N)
    (hj : Bijective j.π) (ho : Orientable M.pts) :
    Integral.cyclic H N ⊆ Integral.push j (Integral.cyclic H M) :=
  Integral.subset_image H p.pullback j hj ho

theorem lemma_4_3_abelianization (p : Library.Restriction) (j : Emb M N)
    (hj : Bijective j.π) (ho : Orientable M.pts) (v : HOne M) (d : ℕ) :
    (signedClass (j.hOne v),d) ∈ cyclicSurgery N → (signedClass v,d) ∈ cyclicSurgery M :=
  Brunnian.lemma_4_3 p.pullback j hj ho v d

end Paper
end Brunnian
