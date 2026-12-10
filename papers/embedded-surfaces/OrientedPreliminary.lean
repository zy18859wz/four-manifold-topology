import SeedIntegralOrientation
import EmbeddedSurfaces.Geometry.HorizontalPreferred

/-! Simultaneous based horizontal isomorphisms for the actual oriented
genus-g preliminary model, with the integral orientations constructed. -/
noncomputable section
open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option maxHeartbeats 1200000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.OrientedPreliminary
open Rim RimIncidence ProductMarking PageBoundary LongitudeSubgroups DiskHistory Horizontal
attribute [local irreducible] ProductMarking.actual Horizontal.horizontalLoop Horizontal.base DiskWhiskers.base DiskHistory.preliminary
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (a : Fin g → LongArc) (s : ∀ i, Cutoff (a i)) (T : ∀ i, FramedTube (s i))
  (hg : 0 < g)
  (ab : ∀ i, Group.Abelianization (Loops (Cutoff.SliceExterior (a i)) (FramedTube.endCircle (s i) 1)) ≃* Zc)
variable (positive : ∀ i, ab i (Group.Abelianization.of (meridian (FramedTube.endCircle (s i)) 1)) = .ofAdd 1)
  (hinf : ∀ i, orderOf (localLongitude a s T (signedFactorCharacter a s ab) i) = 0)
local notation "q₀" => base p L a s
local notation "roof" => DiskWhiskers.base p L a s
local notation "G₀" => Loops (DiskWhiskers.Exterior p L a) roof
local notation "ell" => longitude p L a s T (signedFactorCharacter a s ab)
local notation "U₀" => longitudeSubgroup p L a s T (signedFactorCharacter a s ab)
local notation "h₊" => fromUpper p L a s q₀
local notation "h₋" => fromLower p L a s q₀

/-- The whole disk history applied to the actual oriented genus-g surface. -/
def embedding : SurfaceIn (roundSphere 4 (by decide) fourSphereOrientation) :=
  DiskHistory.oriented p L a (integralOrientation g hg) fourSphereOrientation
    (List.finRange g) (List.nodup_finRange g)

theorem genus : HasGenus (embedding p L a hg).surface g := closedSurface_hasGenus g hg

include hg positive hinf in
theorem proposition_4_2 :
    ∃ (D : ProductTube (preliminary p L a)) (c : G₀ →* Zc),
      let h := D.unitSection (ContinuousMap.const _ 1)
      ∃ (b : Arrow roof (h (q₀).val)) (J : Loops (Page g) (south g) ≃* U₀),
        let ρ := mapBasedLoops h b
        (∀ i, c (SurfaceFactor.signedMeridian p L a s i) = .ofAdd 1) ∧
        c.ker = commutator G₀ ∧ ρ.range ≤ commutator G₀ ∧
        (∀ w, ρ (h₊ w) = (J w).val ∧ ρ (h₋ w) = (J w).val) ∧
        (∀ i z, let y := toLoop (.mk (horizontalLoop p L a s q₀ i z))
                ρ (h₊ y) = ell i ∧ ρ (h₋ y) = ell i) ∧
        Function.Injective h₊ ∧ Function.Injective h₋ := by
  exact Horizontal.proposition_4_2_signed p L a s T (integralOrientation g hg) fourSphereOrientation hg ab positive hinf

end EmbeddedSurfaces.Geometry.Seed.OrientedPreliminary
#print axioms EmbeddedSurfaces.Geometry.Seed.OrientedPreliminary.proposition_4_2
