import SurfaceConcordance.SubgroupCover
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-! Real charted spaces, including models with boundary and corners, have
contractible open neighbourhoods. This discharges the local topological
hypotheses in the subgroup-cover existence theorem. -/
namespace SurfaceConcordance
open Metric Set Filter Topology
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

include J in
theorem chart_contractible_neighbourhood (x : M) (U : Set M) (hU : U ∈ 𝓝 x) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ContractibleSpace V := by
  let e := chartAt H x
  have hx : x ∈ e.source := mem_chart_source H x
  have ht : e x ∈ e.symm.source := e.map_source hx
  have h0 : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    (e.symm.continuousAt ht).preimage_mem_nhds (by rwa [e.left_inv hx])
  have hw := inter_mem (e.symm.open_source.mem_nhds ht) h0
  rw [J.isClosedEmbedding.isEmbedding.isInducing.nhds_eq_comap,mem_comap] at hw
  obtain ⟨W,hW,sub⟩ := hw
  obtain ⟨r,hr,subr⟩ := Metric.mem_nhds_iff.mp hW
  let T := J ⁻¹' ball (J (e x)) r
  have he : e x ∈ T := Metric.mem_ball_self hr
  have hT : T ⊆ e.symm.source := fun _ h => (sub (subr h)).1
  have hc : Convex ℝ (J '' T) := by
    unfold T
    rw [image_preimage_eq_inter_range]
    exact (convex_ball _ _).inter J.convex_range
  have hs : ContractibleSpace T :=
    (J.isClosedEmbedding.isEmbedding.homeomorphImage T).contractibleSpace_iff.mpr
      (hc.contractibleSpace ⟨_,mem_image_of_mem J he⟩)
  refine ⟨e.symm '' T,e.symm.isOpen_image_of_subset_source (isOpen_ball.preimage J.continuous) hT,
    ⟨e x,he,e.left_inv hx⟩,?_,(e.symm.homeomorphOfImageSubsetSource hT rfl).contractibleSpace_iff.mp hs⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (sub (subr hz)).2

include J in
theorem chart_semilocallySimplyConnected : SemilocallySimplyConnected M := by
  intro x
  obtain ⟨V,hV,hx,-,hc⟩ := chart_contractible_neighbourhood J x Set.univ univ_mem
  let _ := hc
  refine ⟨V,hV,hx,fun g => ?_⟩
  rw [Subsingleton.elim g 1,map_one]

include J in
theorem chart_locallyPathConnected : LocallyPathConnectedSpace M := by
  constructor
  intro x
  rw [Filter.hasBasis_self]
  intro U hU
  obtain ⟨V,hV,hx,sub,hc⟩ := chart_contractible_neighbourhood J x U hU
  let _ := hc
  exact ⟨V,hV.mem_nhds hx,isPathConnected_iff_pathConnectedSpace.mpr inferInstance,sub⟩

include J in
theorem chart_pathConnected [ConnectedSpace M] : PathConnectedSpace M := by
  have : LocallyPathConnectedSpace M := chart_locallyPathConnected J
  exact PathConnectedSpace.of_locallyPathConnectedSpace

include J in
theorem chart_subgroupCover [ConnectedSpace M] (x : M) (K : Subgroup (FundamentalGroup M x)) :
    Nonempty (SubgroupCover x K) := by
  have : LocallyPathConnectedSpace M := chart_locallyPathConnected J
  have : PathConnectedSpace M := chart_pathConnected J
  exact External.hatcher_subgroup_cover (chart_semilocallySimplyConnected J) x K

end SurfaceConcordance
