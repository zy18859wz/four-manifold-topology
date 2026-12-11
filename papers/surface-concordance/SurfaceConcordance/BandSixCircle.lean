import SurfaceConcordance.BandSixPlace
import SurfaceConcordance.StraightenBranches

/-! The smooth circle atlas is constructed from the actual real cover.
The local translation calculation proves compatibility in every chart. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]

theorem branch (x : Ang) : ∃ e : OpenPartialHomeomorph Ang ℝ,
    x ∈ e.source ∧ (e.symm : ℝ → Ang) = angle := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨e,he,eq⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).isLocalHomeomorph r
  refine ⟨e.symm,?_,eq.symm⟩
  rw [eq]
  exact e.map_source he

def angleChart (x : Ang) := (branch x).choose
theorem chart_mem (x : Ang) : x ∈ (angleChart x).source := (branch x).choose_spec.1
theorem chart_angle (x : Ang) : ((angleChart x).symm : ℝ → Ang) = angle :=
  (branch x).choose_spec.2

def angularAtlas : ChartedSpace ℝ Ang where
  atlas := range angleChart
  chartAt := angleChart
  mem_chart_source := chart_mem
  chart_mem_atlas := mem_range_self

attribute [local instance] angularAtlas

theorem coeff (x : Ang) {r : ℝ} (hr : angle r ∈ (angleChart x).source) :
    ContDiffAt ℝ ∞ ((angleChart x) ∘ angle) r := by
  have ca : Continuous angle := (AddCircle.isCoveringMap_coe (1:ℝ)).continuous
  have ca' := (angleChart x).continuousAt hr
  have ag : ∀ᶠ t in 𝓝 r, ((angleChart x (angle t) : ℝ) : Ang) = ((id t : ℝ) : Ang) := by
    filter_upwards [ca.continuousAt.preimage_mem_nhds ((angleChart x).open_source.mem_nhds hr)] with t ht
    change angle (angleChart x (angle t)) = angle t
    simpa only [chart_angle] using (angleChart x).left_inv (show angle t ∈ (angleChart x).source from ht)
  obtain ⟨d,e⟩ := local_lift_translation (ca'.comp ca.continuousAt) continuousAt_id ag
  exact (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq e

theorem angularManifold : IsManifold 𝓘(ℝ,ℝ) ∞ Ang := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨x,rfl⟩ ⟨y,rfl⟩ r hr
  have a : (angleChart x).symm r ∈ (angleChart y).source := hr.1.2
  change ContDiffWithinAt ℝ ∞ ((angleChart y) ∘ (angleChart x).symm) _ r
  rw [chart_angle x] at a ⊢
  exact (coeff _ a).contDiffWithinAt

attribute [local instance] angularManifold

theorem angle_smooth : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ angle := by
  intro r
  exact contMDiffAt_iff_target.mpr
    ⟨(AddCircle.isCoveringMap_coe (1:ℝ)).continuous.continuousAt,
      (coeff _ (chart_mem (angle r))).contMDiffAt⟩

theorem real_branch (x : Ang) :
    ∃ u : Ang → ℝ, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ u x ∧ ∀ᶠ y in 𝓝 x, angle (u y) = y := by
  let a := angleChart x
  have ha := (angleChart x).open_source.mem_nhds (chart_mem x)
  refine ⟨a,(contMDiffOn_chart (I:=𝓘(ℝ,ℝ)) (x:=x)).contMDiffAt ha,?_⟩
  filter_upwards [ha] with y hy
  rw [← chart_angle x]
  exact a.left_inv hy

end SurfaceConcordance.GraphBuild.Separation

