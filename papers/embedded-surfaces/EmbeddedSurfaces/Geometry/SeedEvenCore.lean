import EmbeddedSurfaces.Geometry.SeedEvenHorizontalBridge
import EmbeddedSurfaces.Geometry.RimSourceSlope
import EmbeddedSurfaces.Geometry.SeedEvenPeripheral

/-! First vertical faithfulness using an identification of oriented based
curves in the original parameter surface. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 500000
namespace EmbeddedSurfaces.Geometry.Seed.EvenVertical
open ProductMarking PageBoundary PageCover Horizontal Rim Rim.NormalUpdate Rim.RoofStep RimIncidence
attribute [local irreducible] ProductMarking.actual Horizontal.base DiskWhiskers.base
variable (r : ℕ) (hr : 0<r) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
variable (arcs : Fin (2*r) → LongArc) (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
variable (marks : ∀ i, Loops _ (FramedTube.endCircle (ss i) 1) →* Zc)
variable (pos : ∀ i, marks i (meridian (FramedTube.endCircle (ss i)) 1) = .ofAdd 1)
variable (inf : ∀ i, orderOf (LongitudeSubgroups.localLongitude arcs ss ts marks i) = 0)
variable (o : Orientation 2 (surface (2*r))) (v : Orientation 4 (StandardSphere 4))
local notation "n₀" => 2*r
local notation "up" => Horizontal.upper n₀
local notation "low" => Horizontal.lower n₀
local notation "point" => up (south n₀)
local notation "q₀" => Horizontal.base p L arcs ss
local notation "down" => Path.Homotopic.Quotient.mk (Horizontal.lambda n₀)
local notation "pre" => DiskHistory.preliminary p L arcs

local notation "boundarySubgroup" => (peripheral (evenRegions r hr) ()).range

include hr pos inf o v in
/-- Choose the old tubular section by Proposition 4.2. Any aligned first
vertical surgery with the indicated oriented meridian, perimeter slope and
one-crossing access data then has a faithful genuine normal section. -/
theorem first_vertical_from_core :
    ∃ (D : ProductTube pre) (χ : Loops (OpenComplement pre) ((D.unitSection (ContinuousMap.const _ 1)) point) →* Zc),
      ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart ∧
      ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target ∧
      (∃ path : Path (DiskWhiskers.base p L arcs ss) ((D.unitSection (ContinuousMap.const _ 1)) point),
        ∀ i, χ ((rebase path).symm (SurfaceFactor.signedMeridian p L arcs ss i)) = .ofAdd 1) ∧
      ∀ (c : Coordinates (preliminarySurface r p L arcs o v)) (k : LongArc) (s : Cutoff k) (T : FramedTube s)
        (h : Aligned c s D) (θ : Circle) (a : Path point (entry c s θ))
        (b : Path (exitPoint c s θ) (low (south n₀))),
        (∀ x, up x ∈ access c s) → (∀ x, low x ∈ access c s) →
        (∀ t, a t ∈ access c s) → (∀ t, b t ∈ access c s) →
        Path.Homotopic (Horizontal.lambda n₀) (route c s θ a b) →
        let changeBase := rebase ((referencePath c s D h θ a).map (Cutoff.outsideIntoOld c s).continuous)
        χ (changeBase (Cutoff.oldMeridian c s)) = .ofAdd 1 →
        ∀ (γ : Zc ≃* boundarySubgroup),
          sourceSlope c s θ a = onLoops up (south n₀) (γ (.ofAdd 1) : Loops (Page n₀) (south n₀)) →
          ∀ (χK : Loops _ (s.normalCircle 1) →* Zc),
            χK (meridian s.normalCircle 1) = .ofAdd 1 →
            χK (BasedDiskGroup.toCenter s (T.constantLongitude 1)) = 1 →
            orderOf (BasedDiskGroup.toCenter s (T.constantLongitude 1)) = 0 →
            ∃ B : ProductTube (c.replaceMap k),
              Injective (onLoops (B.unitSection (ContinuousMap.const _ 1)) point) := by
  obtain ⟨D,χ,fwd,rev,hm,ready⟩ := first_vertical r hr p L arcs ss ts marks pos inf o v
  refine ⟨D,χ,fwd,rev,hm,?_⟩
  intro c k s T h θ a b hu hv ha hb across e positive γ core χK kp kz ki
  apply ready c k s T h θ a b hu hv ha hb across positive γ _ χK kp kz ki
  exact (pushes_slope c s D h θ a).trans (congrArg (onLoops (D.unitSection (ContinuousMap.const _ 1)) point) core)

include hr pos inf o v in
/-- Choose the old tubular section by Proposition 4.2. Any aligned first
vertical surgery with the indicated oriented meridian, perimeter slope and
one-crossing access data then has a faithful genuine normal section. -/
theorem first_vertical_main :
    ∃ (D : ProductTube pre) (χ : Loops (OpenComplement pre) ((D.unitSection (ContinuousMap.const _ 1)) point) →* Zc),
      ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart ∧
      ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target ∧
      (∃ path : Path (DiskWhiskers.base p L arcs ss) ((D.unitSection (ContinuousMap.const _ 1)) point),
        ∀ i, χ ((rebase path).symm (SurfaceFactor.signedMeridian p L arcs ss i)) = .ofAdd 1) ∧
      ∀ (c : Coordinates (preliminarySurface r p L arcs o v)) (k : LongArc) (s : Cutoff k) (T : FramedTube s)
        (h : Aligned c s D) (θ : Circle) (a : Path point (entry c s θ))
        (b : Path (exitPoint c s θ) (low (south n₀))),
        (∀ x, up x ∈ access c s) → (∀ x, low x ∈ access c s) →
        (∀ t, a t ∈ access c s) → (∀ t, b t ∈ access c s) →
        Path.Homotopic (Horizontal.lambda n₀) (route c s θ a b) →
        let changeBase := rebase ((referencePath c s D h θ a).map (Cutoff.outsideIntoOld c s).continuous)
        χ (changeBase (Cutoff.oldMeridian c s)) = .ofAdd 1 →
        sourceSlope c s θ a = onLoops up (south n₀) (SeamLongitudes.main (2*r) (by omega)) →
          ∀ (χK : Loops _ (s.normalCircle 1) →* Zc),
            χK (meridian s.normalCircle 1) = .ofAdd 1 →
            χK (BasedDiskGroup.toCenter s (T.constantLongitude 1)) = 1 →
            orderOf (BasedDiskGroup.toCenter s (T.constantLongitude 1)) = 0 →
            ∃ B : ProductTube (c.replaceMap k),
              Injective (onLoops (B.unitSection (ContinuousMap.const _ 1)) point) := by
  obtain ⟨D,χ,fwd,rev,hm,ready⟩ := first_vertical_from_core r hr p L arcs ss ts marks pos inf o v
  refine ⟨D,χ,fwd,rev,hm,?_⟩
  intro c k s T h θ a b hu hv ha hb across e positive core χK kp kz ki
  apply ready c k s T h θ a b hu hv ha hb across positive (evenBoundaryIso r hr) _ χK kp kz ki
  exact core.trans (congrArg (onLoops up (south n₀)) (even_generator r hr)).symm

end EmbeddedSurfaces.Geometry.Seed.EvenVertical
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenVertical.first_vertical_from_core
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenVertical.first_vertical_main
