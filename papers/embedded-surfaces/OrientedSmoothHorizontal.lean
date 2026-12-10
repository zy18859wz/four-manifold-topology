import OrientedPreliminary
import EmbeddedSurfaces.Geometry.SeedDiffeomorphicNormalTube
import EmbeddedSurfaces.Geometry.SmoothInverseGauge
import EmbeddedSurfaces.Geometry.SmoothNormalGauge
import EmbeddedSurfaces.Geometry.HorizontalPreferred

/-! Simultaneous based horizontal isomorphisms for the actual oriented
genus-g preliminary model, with the integral orientations constructed. -/
noncomputable section
open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen ContDiff Manifold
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

include hg positive hinf in
/-- One global normal chart, smooth in both directions, realizes both named page
restrictions and the derived subgroup normalization at the same basepoint. -/
theorem smooth_proposition_4_2 :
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
        Function.Injective h₊ ∧ Function.Injective h₋ := by
  let χ := signedFactorCharacter a s ab
  let o := integralOrientation g hg
  let v := fourSphereOrientation
  have pos (i : Fin g) : χ i (meridian (FramedTube.endCircle (s i)) 1) = .ofAdd 1 := positive i
  obtain ⟨D,hD,hI⟩ := NormalGerm.diffeomorphic_productTube p L a s T
  obtain ⟨u,hu,b,eqn⟩ := SurfaceFactor.based_normal_smooth p L a s (normalized a s T χ) q₀ D
  obtain ⟨c,hc,hj⟩ := SurfaceFactor.extend_characters p L a s χ pos o v hg
  obtain ⟨J,words,letters,upperInj,lowerInj⟩ := horizontal_restrictions p L a s q₀ T χ pos o v hg hinf
  let i₀ : Fin g := ⟨0,hg⟩
  have hk := (SurfaceFactor.unique_primitive p L a s o v ab positive c i₀ (hc i₀)).1
  have hz := SurfaceFactor.calibrated p L a s T q₀ χ pos c hj
  refine ⟨D.reframe u,c,D.reframe_smooth hD hu,D.reframe_inverse_smooth u hI hu,?_⟩
  dsimp only
  rw [D.reframe_section]
  refine ⟨b,J,hc,hk,?_,?_,?_,upperInj,lowerInj⟩
  · rw [eqn,←hk]
    rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun hz x
  · rw [eqn]; exact words
  · rw [eqn]
    intro i z
    rw [horizontalLoop_class]
    exact letters i

end EmbeddedSurfaces.Geometry.Seed.OrientedPreliminary
#print axioms EmbeddedSurfaces.Geometry.Seed.OrientedPreliminary.smooth_proposition_4_2
