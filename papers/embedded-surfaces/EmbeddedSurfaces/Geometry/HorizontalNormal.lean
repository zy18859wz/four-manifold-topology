import EmbeddedSurfaces.Geometry.SeedHorizontal
import EmbeddedSurfaces.Geometry.SeedNormalSection

/-! The horizontal calculation with a genuine, constructed global normal
tube. The same meridian character, section, exterior basepoint and page
basis serve both restrictions. -/
noncomputable section
open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Seed.Horizontal
open Rim RimIncidence ProductMarking PageBoundary LongitudeSubgroups DiskHistory
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (a : Fin g → LongArc) (s : ∀ i, Cutoff (a i)) (T : ∀ i, FramedTube (s i))
  (χ : ∀ i, Loops _ (FramedTube.endCircle (s i) 1) →* Zc)
  (positive : ∀ i, χ i (meridian (FramedTube.endCircle (s i)) 1) = .ofAdd 1)
  (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4)) (hg : 0 < g)
  (hinf : ∀ i, orderOf (localLongitude a s T χ i) = 0)
local notation "q₀" => base p L a s
local notation "roof" => DiskWhiskers.base p L a s
local notation "G₀" => Loops (DiskWhiskers.Exterior p L a) roof
local notation "ell" => longitude p L a s T χ
local notation "U₀" => longitudeSubgroup p L a s T χ
local notation "h₊" => fromUpper p L a s q₀
local notation "h₋" => fromLower p L a s q₀

include positive o v hg hinf in
/-- Proposition 4.2 for the actual marked framed-arc realization. The
positive signed characters and infinite order of the normalized local
longitudes are the knot-side inputs; the orientations belong to the
marked van Kampen presentation. -/
theorem proposition_4_2 :
    ∃ (D : ProductTube (preliminary p L a)) (c : G₀ →* Zc),
      let h := D.unitSection (ContinuousMap.const _ 1)
      ∃ (b : Arrow roof (h (q₀).val)) (J : Loops (Page g) (south g) ≃* U₀),
        let ρ := mapBasedLoops h b
        (∀ i, c (SurfaceFactor.signedMeridian p L a s i) = .ofAdd 1) ∧ c.comp ρ = 1 ∧
        (∀ w, ρ (h₊ w) = (J w).val ∧ ρ (h₋ w) = (J w).val) ∧
        (∀ i, let y := (pageBasis p L a s q₀).symm (FreeGroup.of i)
              ρ (h₊ y) = ell i ∧ ρ (h₋ y) = ell i) ∧
        Function.Injective h₊ ∧ Function.Injective h₋ := by
  obtain ⟨c,hc,hj⟩ := SurfaceFactor.extend_characters p L a s χ positive o v hg
  let D := NormalGerm.productTube p L a s T
  obtain ⟨u,b,eqn⟩ := SurfaceFactor.based_normal p L a s (normalized a s T χ) q₀ D
  obtain ⟨J,words,letters,upperInj,lowerInj⟩ := horizontal_restrictions p L a s q₀ T χ positive o v hg hinf
  refine ⟨D.reframe u,c,b,J,?_⟩
  dsimp only
  rw [eqn]
  exact ⟨hc,SurfaceFactor.calibrated p L a s T q₀ χ positive c hj,words,letters,upperInj,lowerInj⟩

end EmbeddedSurfaces.Geometry.Seed.Horizontal
#print axioms EmbeddedSurfaces.Geometry.Seed.Horizontal.proposition_4_2
