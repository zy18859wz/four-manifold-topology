import EmbeddedSurfaces.Geometry.HorizontalNormal
import EmbeddedSurfaces.Geometry.SeedHorizontalLoops
import EmbeddedSurfaces.Geometry.SeedNormalAbelianization

/-! The based statement on concrete loop representatives. Signed local
abelianizations fix the normalization on the entire surface group. -/
noncomputable section
open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option maxHeartbeats 1200000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.Horizontal
open Rim RimIncidence ProductMarking PageBoundary LongitudeSubgroups DiskHistory
attribute [local irreducible] ProductMarking.actual horizontalLoop base DiskWhiskers.base DiskHistory.preliminary
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (a : Fin g → LongArc) (s : ∀ i, Cutoff (a i)) (T : ∀ i, FramedTube (s i))
  (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4)) (hg : 0 < g)
  (ab : ∀ i, Group.Abelianization (Loops (Cutoff.SliceExterior (a i)) (FramedTube.endCircle (s i) 1)) ≃* Zc)
def signedFactorCharacter (i : Fin g) :
    Loops (Cutoff.SliceExterior (a i)) (FramedTube.endCircle (s i) 1) →* Zc :=
  (ab i).toMonoidHom.comp Group.Abelianization.of
variable (positive : ∀ i, ab i (Group.Abelianization.of (meridian (FramedTube.endCircle (s i)) 1)) = .ofAdd 1)
  (hinf : ∀ i, orderOf (localLongitude a s T (signedFactorCharacter a s ab) i) = 0)
local notation "q₀" => base p L a s
local notation "roof" => DiskWhiskers.base p L a s
local notation "G₀" => Loops (DiskWhiskers.Exterior p L a) roof
local notation "ell" => longitude p L a s T (signedFactorCharacter a s ab)
local notation "U₀" => longitudeSubgroup p L a s T (signedFactorCharacter a s ab)
local notation "h₊" => fromUpper p L a s q₀
local notation "h₋" => fromLower p L a s q₀

include o v hg positive hinf in
theorem proposition_4_2_signed :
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
  have hpos (i : Fin g) : signedFactorCharacter a s ab i (meridian (FramedTube.endCircle (s i)) 1) = .ofAdd 1 := positive i
  have H := @proposition_4_2 g p L a s T (signedFactorCharacter a s ab) hpos o v hg hinf
  obtain ⟨D,c,b,J,hm,hz,hw,hy,hu,hl⟩ := H
  let i₀ : Fin g := ⟨0,hg⟩
  have hk := (SurfaceFactor.unique_primitive p L a s o v ab positive c i₀ (hm i₀)).1
  refine ⟨D,c,b,J,hm,hk,?_,hw,?_,hu,hl⟩
  · rw [← hk]
    rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun hz x
  · intro i z
    dsimp only
    rw [horizontalLoop_class]
    exact hy i

end EmbeddedSurfaces.Geometry.Seed.Horizontal
#print axioms EmbeddedSurfaces.Geometry.Seed.Horizontal.proposition_4_2_signed
