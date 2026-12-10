import EvenFirstSmooth
import EmbeddedSurfaces.Geometry.AnnularCutCover
import EmbeddedSurfaces.Geometry.SeedEvenFirstPrimitive

/-! The HNN presentation formed by cutting the actual even smooth first
circle, using its primitive based class and its connected complement. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped ContDiff Manifold OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Seed.EvenSmoothCut
open RimIncidence Rim.Cutoff Rim.RoofStep EvenFirstSmooth CollaredCircle MarkedAnnulusPaths
variable (r : ℕ) (hr : 0<r) {d : ℝ} (M : Realization (strip r hr) d) (hd : 0<d)
local notation "j" => chartMap M

theorem core_injective : Injective (onLoops (smoothCore M) 1) := by
  obtain ⟨p,hp⟩ := signed r hr M
  apply AnnularCut.essential_of_character (chartMap M) p (EvenFirstPrimitive.character r hr (FirstEvenLines.i₀ r hr))
  have gen : (winding (1:Circle)).symm (.ofAdd 1) = toLoop (.mk turn) :=
    (winding (1:Circle)).symm_apply_eq.mpr winding_turn.symm
  change EvenFirstPrimitive.character r hr (FirstEvenLines.i₀ r hr) (rebase p (onLoops (smoothCore M) 1 ((winding 1).symm (.ofAdd 1))))=_
  rw [gen]
  exact (congrArg (EvenFirstPrimitive.character r hr (FirstEvenLines.i₀ r hr)) hp).trans (EvenFirstPrimitive.candidate_positive r hr)

include hd in
theorem cut_connected : IsPathConnected (AnnularCut.removed (chartMap M) 0)ᶜ := by
  rw [AnnularCut.zero_band]; exact nonseparating r hr M hd

def decomposition :=
  AnnularCut.presentation (chartMap M) (chartMap_open M) 0 le_rfl
    (cut_connected r hr M hd) (core_injective r hr M)

end EmbeddedSurfaces.Geometry.Seed.EvenSmoothCut
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenSmoothCut.core_injective
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenSmoothCut.decomposition
