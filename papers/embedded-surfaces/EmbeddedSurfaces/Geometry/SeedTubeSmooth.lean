import EmbeddedSurfaces.Geometry.SeedTube
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Seed.Tube
variable (g : ℕ)
private abbrev I := (𝓡 2).prod 𝓘(ℝ,ℂ)

/-- The forward parametrization is smooth on its entire product domain. -/
theorem smooth_affine : ContMDiff I 𝓘(ℝ,Puncture.Four) ∞ (affine g) := by
  intro q
  have a : ContMDiffAt I 𝓘(ℝ,Space) ∞ (fun u : surface g × ℂ => u.1.val) q :=
    ((affine_embedding g).contMDiff.comp contMDiff_fst).contMDiffAt
  have n := (Frame.outward_smooth q.1).contMDiffAt.comp q a
  have y : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun u : surface g × ℂ => -u.2.im) q :=
    (Complex.imCLM.contDiff.contMDiff.comp contMDiff_snd).contMDiffAt.neg
  have x : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun u : surface g × ℂ => u.2.re) q :=
    (Complex.reCLM.contDiff.contMDiff.comp contMDiff_snd).contMDiffAt
  have b : ContDiff ℝ ∞ (beta g) := OpenPartialHomeomorph.contDiff_univBall
  exact (a.add ((b.contMDiff.contMDiffAt.comp q y).smul n)).prodMk_space x

theorem framed_smooth (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four) :
    ContMDiff I (𝓡 4) ∞ (framed g p L).chart := by
  letI : Fact (Module.finrank ℝ (Euclid 5) = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let e := stereographic' 4 p
  have he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (StandardSphere 4) :=
    IsManifold.subset_maximalAtlas (show e ∈ atlas (Euclid 4) (StandardSphere 4) from ⟨p,rfl⟩)
  have hs : ContMDiffOn 𝓘(ℝ,Puncture.Four) (𝓡 4) ∞ (Rim.puncture p L).symm (Rim.puncture p L).target :=
    (contMDiffOn_symm_of_mem_maximalAtlas he).comp L.symm.contDiff.contMDiff.contMDiffOn inter_subset_right
  rw [Rim.puncture_target,contMDiffOn_univ] at hs
  exact hs.comp (smooth_affine g)

end EmbeddedSurfaces.Geometry.Seed.Tube
