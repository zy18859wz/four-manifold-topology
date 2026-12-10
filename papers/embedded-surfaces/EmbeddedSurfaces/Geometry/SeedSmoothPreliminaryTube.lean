import EmbeddedSurfaces.Geometry.SeedDiffeomorphicNormalTube

/-! A globally defined smooth forward parametrization of an open product
tube of the actual preliminary surface, obtained by shrinking within the
open smooth domain of the modified germ. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open Set Topology Manifold
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Seed.NormalGerm
open Rim DiskHistory
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (a : Fin g → LongArc) (s : ∀ i, Cutoff (a i)) (T : ∀ i, FramedTube (s i))
local notation "SM" => (𝓡 2).prod 𝓘(ℝ,ℂ)

include s T in
theorem smooth_productTube :
    ∃ D : ProductTube (preliminary p L a), ContMDiff SM (𝓡 4) ∞ D.chart := by
  obtain ⟨D,forward,_⟩ := diffeomorphic_productTube p L a s T
  exact ⟨D,forward⟩

end EmbeddedSurfaces.Geometry.Seed.NormalGerm
#print axioms EmbeddedSurfaces.Geometry.Seed.NormalGerm.smooth_productTube
