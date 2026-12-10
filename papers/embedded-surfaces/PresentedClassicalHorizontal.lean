import FramedEvenSeed
import OrientedSmoothHorizontal
import EmbeddedSurfaces.Geometry.RimKnotPresentation

/-! Surface seeds for framed presentations of classical knots. The only
group-theoretic hypothesis on a presented closed knot is the conventional
incompressibility of its peripheral torus in its complement. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen ContDiff Manifold
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.PresentedClassicalSeeds
open Rim RimIncidence KnotAbelianization OrientedCap FramedSeedGroups ProductMarking PageBoundary LongitudeSubgroups DiskHistory Horizontal
attribute [local irreducible] ProductMarking.actual Horizontal.horizontalLoop Horizontal.base DiskWhiskers.base DiskHistory.preliminary
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four) (hg : 0<g)
    {J : Fin g → ClassicalKnot} (P : ∀ i, FramedPresentation (J i)) (incompressible : ∀ i, IncompressiblePeriphery (J i))
local notation "a" => (fun i : Fin g => (P i).arc)
local notation "s" => (fun i : Fin g => (P i).cutoff)
local notation "T" => (fun i : Fin g => (P i).tube)
local notation "ab" => (fun i : Fin g => endEquiv (P i).tube)
local notation "q₀" => base p L a s
local notation "roof" => DiskWhiskers.base p L a s
local notation "G₀" => Loops (DiskWhiskers.Exterior p L a) roof
local notation "ell" => LongitudeSubgroups.longitude p L a s T (signedFactorCharacter a s ab)
local notation "U₀" => longitudeSubgroup p L a s T (signedFactorCharacter a s ab)
local notation "h₊" => fromUpper p L a s q₀
local notation "h₋" => fromLower p L a s q₀

include hg incompressible in
/-- One global normal chart, smooth in both directions, realizes both named page
restrictions and the derived subgroup normalization at the same basepoint. -/
theorem horizontal :
    ∃ (D : ProductTube (preliminary p L a)) (c : G₀ →* Zc),
      ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart ∧
      ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target ∧
      let h := D.unitSection (ContinuousMap.const _ 1)
      ∃ (b : Arrow roof (h (q₀).val)) (J : Loops (Page g) (south g) ≃* U₀),
        let ρ := mapBasedLoops h b
        (∀ i, c (SurfaceFactor.signedMeridian p L a s i) = .ofAdd 1) ∧
        c.ker = commutator G₀ ∧ ρ.range ≤ commutator G₀ ∧
        (∀ w, ρ (h₊ w) = (J w).val ∧ ρ (h₋ w) = (J w).val) ∧
        (∀ i z, let y := toLoop (.mk (horizontalLoop p L a s q₀ i z))
                ρ (h₊ y) = ell i ∧ ρ (h₋ y) = ell i) ∧
        Function.Injective h₊ ∧ Function.Injective h₋ :=
  OrientedPreliminary.smooth_proposition_4_2 p L a s T hg ab (fun i => end_positive (P i).tube)
    (fun i => (P i).infinite (incompressible i) (preferred (P i).tube))

end EmbeddedSurfaces.Geometry.Seed.PresentedClassicalSeeds
#print axioms EmbeddedSurfaces.Geometry.Seed.PresentedClassicalSeeds.horizontal
