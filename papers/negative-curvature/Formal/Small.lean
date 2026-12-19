module

public import Formal.PathModel

@[expose] public section
noncomputable section
namespace Niu.Paths
open Set Topology

/-- Contract inside the open subspace and then include the homotopy into the ambient space. -/
theorem small_of_contractible {M : Type} [TopologicalSpace M] {U : Set M}
    (ho : IsOpen U) [ContractibleSpace U] : Small U := by
  refine ⟨ho, isPathConnected_iff_pathConnectedSpace.mpr inferInstance, ?_⟩
  intro x y p r hp hr
  have hx : x ∈ U := by simpa using hp (mem_range_self 0)
  have hy : y ∈ U := by simpa using hp (mem_range_self 1)
  let lift (q : Path x y) (hq : range q ⊆ U) : Path (⟨x,hx⟩ : U) ⟨y,hy⟩ :=
    { toFun := fun t ↦ ⟨q t, hq (mem_range_self t)⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := by simp
      target' := by simp }
  exact (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift r hr)).map
    (.restrict U (.id _))

/-- Pull back an open Euclidean ball inside the given neighborhood. -/
theorem manifold_basis (M : Type) [TopologicalSpace M] [ChartedSpace Euc4 M] :
    Basis M := by
  intro x V hV hx
  let e := chartAt Euc4 x
  have he : x ∈ e.source := mem_chart_source _ _
  have hn : e '' (V ∩ e.source) ∈ 𝓝 (e x) :=
    e.image_mem_nhds he ((hV.inter e.open_source).mem_nhds ⟨hx, he⟩)
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hn
  have ht : Metric.ball (e x) r ⊆ e.symm.source :=
    hs.trans ((image_mono inter_subset_right).trans e.image_source_subset)
  let _ : ContractibleSpace (Metric.ball (e x) r) := Metric.contractibleSpace_ball hr
  let _ : ContractibleSpace (e.symm '' Metric.ball (e x) r) :=
    (e.symm.homeomorphOfImageSubsetSource ht rfl).symm.contractibleSpace
  refine ⟨_, small_of_contractible (e.symm.isOpen_image_of_subset_source Metric.isOpen_ball ht),
    ⟨e x, Metric.mem_ball_self hr, e.left_inv he⟩, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  obtain ⟨w, ⟨hw, hw'⟩, rfl⟩ := hs hz
  rwa [e.left_inv hw']

theorem manifold_path (M : Type) [TopologicalSpace M] [ChartedSpace Euc4 M]
    [ConnectedSpace M] : PathConnectedSpace M := by
  let _ := ChartedSpace.locallyPathConnectedSpace Euc4 M
  exact pathConnectedSpace_iff_connectedSpace.mpr inferInstance

end Niu.Paths
