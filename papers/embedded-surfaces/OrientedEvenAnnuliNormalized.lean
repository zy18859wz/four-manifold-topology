import EmbeddedSurfaces.Geometry.RimSuccessorEven
import OrientedEvenAnnuli
import EmbeddedSurfaces.Geometry.RimVerticalMeridianEven
import EmbeddedSurfaces.Geometry.RimBlockFromTube
import EmbeddedSurfaces.Geometry.RimTwoBridges
import EmbeddedSurfaces.Geometry.SmoothInverseGauge
import EmbeddedSurfaces.Geometry.SmoothNormalGauge
import EmbeddedSurfaces.Geometry.SeedEvenCore

/-! The actual even vertical implication on the oriented genus-2r model.
An intrinsic smooth annulus supplies its aligned ambient chart. Signed core,
crossing, meridian and local knot hypotheses are explicit. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 500000
namespace EmbeddedSurfaces.Geometry.Seed.OrientedEvenAnnuli
open EvenVertical
open ProductMarking PageBoundary PageCover Horizontal Rim Rim.NormalUpdate Rim.RoofStep RimIncidence
attribute [local irreducible] ProductMarking.actual Horizontal.base DiskWhiskers.base
variable (r : ℕ) (hr : 0<r) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
variable (arcs : Fin (2*r) → LongArc) (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
variable (marks : ∀ i, Loops _ (FramedTube.endCircle (ss i) 1) →* Zc)
variable (pos : ∀ i, marks i (meridian (FramedTube.endCircle (ss i)) 1) = .ofAdd 1)
variable (inf : ∀ i, orderOf (LongitudeSubgroups.localLongitude arcs ss ts marks i) = 0)
local notation "ambOrient" => fourSphereOrientation
local notation "n₀" => 2*r
local notation "up" => Horizontal.upper n₀
local notation "low" => Horizontal.lower n₀
local notation "point" => up (south n₀)
local notation "q₀" => Horizontal.base p L arcs ss
local notation "down" => Path.Homotopic.Quotient.mk (Horizontal.lambda n₀)
local notation "pre" => DiskHistory.preliminary p L arcs

local notation "boundarySubgroup" => (peripheral (evenRegions r hr) ()).range

local notation "surface₀" => preliminarySurface r p L arcs (integralOrientation (2*r) (by omega)) ambOrient

include hr pos inf in
theorem injective_from_annulus_normalized :
    ∃ (D : ProductTube pre) (χ : Loops (OpenComplement pre) ((D.unitSection (ContinuousMap.const _ 1)) point) →* Zc),
      ∃ (fwd : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart)
        (inv : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target),
      χ (Boundary.meridian D.boundary point)=.ofAdd 1 ∧
      (∃ path : Path (DiskWhiskers.base p L arcs ss) ((D.unitSection (ContinuousMap.const _ 1)) point),
        ∀ i, χ ((rebase path).symm (SurfaceFactor.signedMeridian p L arcs ss i)) = .ofAdd 1) ∧
      ∀ (A : PartialDiffeomorph (𝓡 2) annulusModel (surface (2*r)) Annulus ∞) (onto : A.target=univ)
        (k : LongArc) (s : Cutoff k) (T : FramedTube s),
        let c := TubeBlock.coordinates (F:=surface₀) A onto D fwd inv s
        let h := TubeBlock.aligned (F:=surface₀) A onto D fwd inv s
        ∀ (θ : Circle) (a : Path point (entry c s θ))
        (b : Path (exitPoint c s θ) (low (south n₀))),
        (∀ x, up x ∈ access c s) → (∀ x, low x ∈ access c s) →
        (∀ t, a t ∈ access c s) → (∀ t, b t ∈ access c s) →
        Path.Homotopic (Horizontal.lambda n₀) (route c s θ a b) →
        sourceSlope c s θ a = onLoops up (south n₀) (SeamLongitudes.main (2*r) (by omega)) →
          ∀ (χK : Loops _ (s.normalCircle 1) →* Zc),
            χK (meridian s.normalCircle 1) = .ofAdd 1 →
            χK (BasedDiskGroup.toCenter s (T.constantLongitude 1)) = 1 →
            orderOf (BasedDiskGroup.toCenter s (T.constantLongitude 1)) = 0 →
            let B := nextTube c s D T h
            ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ B.chart ∧
            ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ B.chart.symm B.chart.target ∧
            Injective (onLoops (B.unitSection (ContinuousMap.const _ 1)) point) ∧
            SuccessorCharacter.Normalized (Boundary.meridian B.boundary point) (onLoops (B.unitSection (ContinuousMap.const _ 1)) point)
              ((∀ i, IsCyclic (Group.Abelianization (Loops _ (FramedTube.endCircle (ss i) 1)))) ∧
               IsCyclic (Group.Abelianization (Loops _ (s.normalCircle 1)))) := by
  obtain ⟨D,χ,fwd,inv,fiber,signed,ready⟩ := first_vertical_normalized r hr p L arcs ss ts marks pos inf
    (integralOrientation (2*r) (by omega)) ambOrient
  refine ⟨D,χ,fwd,inv,fiber,signed,?_⟩
  intro A onto k s T c h θ a b hu hv ha hb crossing core χK pk zk ik B
  obtain ⟨kf,ki⟩ := nextTube_smooth c s D T h fwd inv
  exact ⟨kf,ki,ready c k s T h θ a b hu hv ha hb crossing core χK pk zk ik⟩

end EmbeddedSurfaces.Geometry.Seed.OrientedEvenAnnuli
#print axioms EmbeddedSurfaces.Geometry.Seed.OrientedEvenAnnuli.injective_from_annulus_normalized
