import EmbeddedSurfaces.Geometry.SeedAtlas
import EmbeddedSurfaces.Geometry.RimKnot

/-! The actual embedded seed in the round four-sphere in stereographic
coordinates, with fourth affine coordinate equal to zero. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Seed

variable (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] (Space × ℝ))
private def ambient := Rim.puncture p L

private theorem ambient_smooth :
    ContMDiffOn (𝓡 4) 𝓘(ℝ,Space × ℝ) ∞ (ambient p L) (ambient p L).source := by
  letI : Fact (Module.finrank ℝ (Euclid 5) = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let s := stereographic' 4 p
  have hs : s ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (StandardSphere 4) :=
    IsManifold.subset_maximalAtlas (show s ∈ atlas (Euclid 4) (StandardSphere 4) from ⟨p,rfl⟩)
  exact L.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas hs).mono inter_subset_left)

private theorem ambient_inverse_smooth :
    ContMDiffOn 𝓘(ℝ,Space × ℝ) (𝓡 4) ∞ (ambient p L).symm (ambient p L).target := by
  letI : Fact (Module.finrank ℝ (Euclid 5) = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let s := stereographic' 4 p
  have hs : s ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (StandardSphere 4) :=
    IsManifold.subset_maximalAtlas (show s ∈ atlas (Euclid 4) (StandardSphere 4) from ⟨p,rfl⟩)
  exact (contMDiffOn_symm_of_mem_maximalAtlas hs).comp
    L.symm.contDiff.contMDiff.contMDiffOn inter_subset_right

/-- The parameter surface as an actual subset of the round four-sphere. -/
def roundMap (g : ℕ) (v : surface g) : StandardSphere 4 := (Rim.puncture p L).symm (v.val,0)

theorem round_embedding (g : ℕ) : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (roundMap p L g) := by
  let a := ambient p L
  have ha : a.target = univ := Rim.puncture_target p L
  refine ⟨⟨ℝ × ℝ,inferInstance,inferInstance,?_⟩,?_⟩
  · intro v
    let c := adaptedAt g v
    let b := c.e.prod (OpenPartialHomeomorph.refl ℝ)
    let J : ((Euclid 2 × ℝ) × ℝ) ≃L[ℝ] Euclid 4 := ContinuousLinearEquiv.ofFinrankEq
      (by simp [Module.finrank_prod,finrank_euclideanSpace_fin])
    let t := (a.trans b).trans J.toHomeomorph.toOpenPartialHomeomorph
    let K := (ContinuousLinearEquiv.prodAssoc ℝ (Euclid 2) ℝ ℝ).symm.trans J
    have hs (w : surface g) : (w.val,(0:ℝ)) ∈ a.target := by rw [ha]; trivial
    have hfb (w : surface g) : a (roundMap p L g w) = (w.val,0) := a.right_inv (hs w)
    have hsrc (w : surface g) (hw : w.val ∈ c.e.source) : roundMap p L g w ∈ t.source := by
      refine ⟨⟨a.map_target (hs w),?_⟩,mem_univ _⟩
      change a (roundMap p L g w) ∈ b.source
      rw [hfb]; exact ⟨hw,mem_univ _⟩
    apply IsImmersionAtOfComplement.mk_of_charts K (c.chart v) t (in_adaptedAt g v)
      (hsrc v (in_adaptedAt g v)) (IsManifold.subset_maximalAtlas (mem_range_self v))
    · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      · have hb : ContDiffOn ℝ ∞ b b.source := c.smooth.prodMap contDiffOn_id
        exact J.contDiff.contMDiff.comp_contMDiffOn ((hb.contMDiffOn.comp
          ((ambient_smooth p L).mono inter_subset_left) inter_subset_right).mono inter_subset_left)
      · have hb : ContDiffOn ℝ ∞ b.symm b.target := c.inverse_smooth.prodMap contDiffOn_id
        exact ((ambient_inverse_smooth p L).comp (hb.contMDiffOn.mono inter_subset_left)
          inter_subset_right).comp J.symm.contDiff.contMDiff.contMDiffOn inter_subset_right
    · exact fun w hw => hsrc w hw
    · intro u hu
      rw [OpenPartialHomeomorph.extend_target] at hu
      have ht : u ∈ (c.chart v).target := hu.1
      change J (b (a (roundMap p L g ((c.chart v).symm u)))) = J ((u,0),0)
      rw [hfb]
      change J ((c.e (((c.chart v).symm u).val)),0) = _
      rw [c.chart_inverse v ht,c.e.right_inv ht]
  · exact (a.symm.isOpenEmbedding ha).isEmbedding.comp
      ((isEmbedding_graph (continuous_const (y := (0:ℝ)))).comp Topology.IsEmbedding.subtypeVal)

theorem roundMap_ne_pole (g : ℕ) (v : surface g) : roundMap p L g v ≠ p := by
  have h := (Rim.puncture p L).map_target (x := (v.val,0)) (by simp)
  simpa [roundMap] using h

def northPole : StandardSphere 4 :=
  ⟨EuclideanSpace.single (0 : Fin 5) 1, by simp [EuclideanSpace.single]⟩

def affineCoordinates : Euclid 4 ≃L[ℝ] (Space × ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Space,Module.finrank_prod])

theorem standard_seed_embedding (g : ℕ) :
    IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (roundMap northPole affineCoordinates g) :=
  round_embedding _ _ _

end EmbeddedSurfaces.Geometry.Seed
