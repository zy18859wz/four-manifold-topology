import EmbeddedSurfaces.Geometry.SeedNormalGerm
import EmbeddedSurfaces.Geometry.SeedTubeDiffeomorph
import EmbeddedSurfaces.Geometry.SmoothTubeShrink

/-! The actual preliminary embedding admits smooth product normal coordinates
in both directions. They arise from the simultaneous modified round germ
by uniform radial compression. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Seed.NormalGerm
open Rim DiskHistory
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (a : Fin g → LongArc) (s : ∀ i, Cutoff (a i)) (T : ∀ i, FramedTube (s i))
local notation "SM" => (𝓡 2).prod 𝓘(ℝ,ℂ)
include s T in
theorem diffeomorphic_productTube_radial :
    ∃ (r : ℝ) (D : ProductTube (preliminary p L a)), 0<r ∧
      (∀ x z, D.chart (x,z)=germ p L a s T (x,OpenPartialHomeomorph.univBall (0:ℂ) r z)) ∧
      ContMDiff SM (𝓡 4) ∞ D.chart ∧ ContMDiffOn (𝓡 4) SM ∞ D.chart.symm D.chart.target :=
  ProductTube.smooth_of_germ_radial (𝓡 2) (𝓡 4) _ _ (preliminary_embedding p L a).isEmbedding.injective
    (germ_zero p L a s T) (fun x => germ_localDiffeomorph_of_framed p L a s T x (Tube.framed_localDiffeomorph g p L x))

include s T in
theorem diffeomorphic_productTube : ∃ D : ProductTube (preliminary p L a),
    ContMDiff SM (𝓡 4) ∞ D.chart ∧ ContMDiffOn (𝓡 4) SM ∞ D.chart.symm D.chart.target := by
  obtain ⟨_,D,_,_,fwd,rev⟩ := diffeomorphic_productTube_radial p L a s T
  exact ⟨D,fwd,rev⟩
end EmbeddedSurfaces.Geometry.Seed.NormalGerm
#print axioms EmbeddedSurfaces.Geometry.Seed.NormalGerm.diffeomorphic_productTube_radial
#print axioms EmbeddedSurfaces.Geometry.Seed.NormalGerm.diffeomorphic_productTube
