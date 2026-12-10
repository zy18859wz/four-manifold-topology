import OddFirstSmooth
import EmbeddedSurfaces.Geometry.AnnularCutCover
import EmbeddedSurfaces.Geometry.SeedOddCircuitWord

/-! The HNN presentation formed by cutting the actual odd smooth first
circle, using its primitive based class and its connected complement. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped ContDiff Manifold OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Seed.OddSmoothCut
open RimIncidence Rim.Cutoff Rim.RoofStep OddFirstSmooth CollaredCircle MarkedAnnulusPaths
variable (r : ℕ) {d : ℝ} (M : Realization (strip r) d) (hd : 0<d)
local notation "j" => chartMap M

theorem core_injective : Injective (onLoops (smoothCore M) 1) := by
  obtain ⟨p,hp⟩ := signed r M
  apply AnnularCut.essential_of_character (chartMap M) p (OddCircuitWord.character r)
  have gen : (winding (1:Circle)).symm (.ofAdd 1) = toLoop (.mk turn) :=
    (winding (1:Circle)).symm_apply_eq.mpr winding_turn.symm
  change OddCircuitWord.character r (rebase p (onLoops (smoothCore M) 1 ((winding 1).symm (.ofAdd 1))))=_
  rw [gen]
  exact (congrArg (OddCircuitWord.character r) hp).trans (OddCircuitWord.positive r)

include hd in
theorem cut_connected : IsPathConnected (AnnularCut.removed (chartMap M) 0)ᶜ := by
  rw [AnnularCut.zero_band]; exact nonseparating r M hd

def decomposition :=
  AnnularCut.presentation (chartMap M) (chartMap_open M) 0 le_rfl
    (cut_connected r M hd) (core_injective r M)

end EmbeddedSurfaces.Geometry.Seed.OddSmoothCut
#print axioms EmbeddedSurfaces.Geometry.Seed.OddSmoothCut.core_injective
#print axioms EmbeddedSurfaces.Geometry.Seed.OddSmoothCut.decomposition
