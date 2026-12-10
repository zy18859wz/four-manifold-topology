import EmbeddedSurfaces.Geometry.SeedSmoothLevelCharts
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth normal fields for the joint level. Local right inverses of the two
differentials are normalized near each point and then patched by a smooth
partition of unity; their right inverse identity is preserved by convexity. -/
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Seed.SmoothLevel

variable {g : ℕ} (D : Data g)
abbrev FrameSpace := Plane →L[ℝ] Space

private theorem frames_exist : ∃ R : Space → FrameSpace, ContDiff ℝ ∞ R ∧
    ∀ p : D.Curve, (fderiv ℝ D.pair p.val).comp (R p.val) = ContinuousLinearMap.id ℝ Plane := by
  let L := fderiv ℝ D.pair
  let idP := ContinuousLinearMap.id ℝ Plane
  let family (x : Space) : Set FrameSpace := ⋂ _ : x ∈ D.locus, (fun r : FrameSpace => (L x).comp r) ⁻¹' {idP}
  have conv (x : Space) : Convex ℝ (family x) := by
    apply convex_iInter
    intro _
    exact (convex_singleton (𝕜:=ℝ) idP).linear_preimage ((ContinuousLinearMap.compL ℝ Plane Space Plane (L x)).toLinearMap)
  have hL : ContDiff ℝ ∞ L := D.smooth_pair.fderiv_right (m:=∞) (by simp)
  have hloc (x : Space) : ∃ U ∈ 𝓝 x, ∃ F : Space → FrameSpace, ContMDiffOn 𝓘(ℝ,Space) 𝓘(ℝ,FrameSpace) ∞ F U ∧
      ∀ y ∈ U, F y ∈ family y := by
    by_cases hx : x∈D.locus
    · obtain ⟨Q,hQ⟩ := (L x).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (D.surjective ⟨x,hx⟩))
      let r : FrameSpace := Q.toContinuousLinearMap
      have hr : (L x).comp r = idP := ContinuousLinearMap.ext (LinearMap.congr_fun hQ)
      let M := fun y => (L y).comp r
      have hM : ContDiff ℝ ∞ M := hL.clm_comp contDiff_const
      let U := {y : Space | (M y).IsInvertible}
      have hU : IsOpen U := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hM.continuous
      have hmx : (M x).IsInvertible := by
        change ((L x).comp r).IsInvertible
        rw [hr]; exact ⟨ContinuousLinearEquiv.refl ℝ Plane,rfl⟩
      refine ⟨U,hU.mem_nhds hmx,fun y => r.comp (M y).inverse,?_,?_⟩
      · apply ContDiffOn.contMDiffOn
        intro y hy
        exact (contDiffAt_const.clm_comp ((show (M y).IsInvertible from hy).contDiffAt_map_inverse.comp y hM.contDiffAt)).contDiffWithinAt
      · intro y hy
        apply mem_iInter.mpr
        intro _
        change (L y).comp (r.comp (M y).inverse)=idP
        rw [← ContinuousLinearMap.comp_assoc]
        exact (show (M y).IsInvertible from hy).self_comp_inverse
    · have hC : IsClosed D.locus := isClosed_singleton.preimage D.smooth_pair.continuous
      exact ⟨D.locusᶜ,hC.isOpen_compl.mem_nhds hx,fun _ => 0,contMDiffOn_const,fun _ h => mem_iInter.mpr (fun hs => (h hs).elim)⟩
  obtain ⟨F,hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n:=⊤) 𝓘(ℝ,Space) conv hloc
  exact ⟨F,contMDiff_iff_contDiff.mp F.contMDiff,fun p => mem_iInter.mp (hF p.val) p.property⟩

def frame : Space → FrameSpace := (frames_exist D).choose
theorem frame_smooth : ContDiff ℝ ∞ (frame D) := (frames_exist D).choose_spec.1
theorem frame_right (p : D.Curve) : (fderiv ℝ D.pair p.val).comp (frame D p.val) = ContinuousLinearMap.id ℝ Plane :=
  (frames_exist D).choose_spec.2 p

end EmbeddedSurfaces.Geometry.Seed.SmoothLevel
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.frame_right
