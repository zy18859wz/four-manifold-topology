import VariableDiskParity
import ForeignVolumeSeed
import DiskSeedAlexander
import DiskMeridianBankTest

/-! The same actual mixed-disk seed supplies the first rigidity tests, the
volume-separated exclusion and the calibrated one-disk Alexander formula. -/
noncomputable section
open Function Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace EmbeddedSurfaces.Geometry.Seed.MixedVolumeSeed
open FillTransport FramedSeedGroups Rim Rim.History Rim.Cutoff KnotAbelianization RecognizedTower
local notation "S₄" => roundSphere 4 (by decide) fourSphereOrientation

variable {k : LongArc} (s : Cutoff k)
def ForGenus (g : ℕ) (hg : 0<g) : Prop :=
  ∀ (arcs : Fin g → LongArc) (ss : ∀ i,Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i)),
    (∀ i,orderOf (longitude (ts i))=0) → (∀ i,EvenReflectKnot.LocalFacts (ss i)) → VariableDiskParity.Realized s hg arcs

private theorem along {g h : ℕ} {hg : 0<g} {hh : 0<h} (eqn : g=h) (proof : ForGenus s g hg) : ForGenus s h hh := by
  cases eqn; exact proof

theorem realized (g : ℕ) (hg : 3≤g) (T : FramedTube s) (inf : orderOf (longitude T)=0) (facts : EvenReflectKnot.LocalFacts s) :
    ForGenus s g (by omega) := by
  by_cases e : g%2=0
  · apply along s (g:=2*(g/2)) (by omega) (hg:=by omega)
    exact VariableDiskParity.even k s T inf facts (g/2) (by omega)
  · apply along s (g:=2*(g/2)+1) (by omega) (hg:=by omega)
    exact VariableDiskParity.odd k s T inf facts (g/2) (by omega)

theorem all_genera (g : ℕ) (hg : 3≤g) (T : FramedTube s) (inf : orderOf (longitude T)=0) (facts : EvenReflectKnot.LocalFacts s)
    (arcs : Fin g → LongArc) (ss : ∀ i,Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
    (orders : ∀ i,orderOf (longitude (ts i))=0) (locals : ∀ i,EvenReflectKnot.LocalFacts (ss i)) :
    ∃ (start : Embedded (closedSurface g (by omega)) S₄) (origin : start.map=DiskHistory.preliminary pole chart arcs)
      (steps : List (FramedSite (closedSurface g (by omega)))) (u : surface g) (b : Band g) (p : Path u (b.core 1)),
      let B := start.perform (steps.map FramedSite.site)
      steps.length=1+g%2 ∧ (∀ a∈steps,a.knot=k) ∧ start.NormalizedAt u ∧
      MarkedParitySeed.Prepared (g:=g) (by omega) B u b p ∧
      (∀ F : MarkedGroup.{0}, (∃ x y : commutator F.carrier, ¬Commute x y) →
        ForeignVolumeSeed.Comparison (EvenReflectKnot.localGroup s) F.carrier → DiskUnmarkedAbsence.All (Exterior B u) F) ∧
      ∀ (D : ∀ i,DiskAssembly.SignedKnot arcs ss i) (P : SignedCover start) (Q : SignedCover B),
        DiskSeedAlexander.TrivialSteps start (steps.map FramedSite.site) P Q →
        (let P₀ := DiskSeedAlexander.castCover (show 0<g by omega) origin P
         let pair := DiskAssembly.terminalMeridian pole chart arcs (integralOrientation g (by omega)) fourSphereOrientation ss (by omega)
         P₀.inCoordinates (P₀.atPoint pair.1) pair.2=Multiplicative.ofAdd 1) →
        ∀ i : Fin g, (∀ j,j≠i → Subsingleton (D j).cover.AlexanderModule) →
          Nonempty (Q.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] (D i).cover.AlexanderModule) := by
  obtain ⟨B,u,b,p,⟨start,steps,origin,norm,len,who,rfl⟩,prep,absent⟩ := realized s g hg T inf facts arcs ss ts orders locals
  exact ⟨start,origin,steps,u,b,p,len,who,norm,prep,fun F n cmp => absent F n (ForeignVolumeSeed.excludes cmp),
    fun D P Q history signed i vanish => DiskSeedAlexander.prescribed (by omega) arcs ss D start origin _ P Q history u norm signed i vanish⟩

end EmbeddedSurfaces.Geometry.Seed.MixedVolumeSeed
#print axioms EmbeddedSurfaces.Geometry.Seed.MixedVolumeSeed.realized
#print axioms EmbeddedSurfaces.Geometry.Seed.MixedVolumeSeed.all_genera
