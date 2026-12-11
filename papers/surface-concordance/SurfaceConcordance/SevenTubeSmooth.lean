import SurfaceConcordance.SevenTubeReplace
import SurfaceConcordance.SevenTubeRank
import SurfaceConcordance.InsertDiskInputs

/-! Smooth immersion at every point of the actual replacement, including
both attaching circles, and global embeddedness on the original source. -/
noncomputable section
namespace SurfaceConcordance.Handle
open Set Topology Manifold Filter Geometric
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Exterior Band

theorem source_chart {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace V S] [IsManifold (𝓡 2) ∞ S] (s : S) (O : Set S) (op : IsOpen O) (hs : s ∈ O) :
    ∃ j : V → S,j 0 = s ∧ Function.Injective j ∧ Patch.Etale (n:=2) j ∧ range j ⊆ O := by
  obtain ⟨j,src,sub,cen,sm,si⟩ := External.interior_coordinates (𝓡 2) 2 (by simp [Euc])
    s BoundarylessManifold.isInteriorPoint O op hs
  have all (x : V) : x ∈ j.source := by rw [src]; exact mem_univ _
  refine ⟨j,cen,fun x y => j.injOn (all x) (all y),⟨?_,?_⟩,?_⟩
  · exact fun x => sm.contMDiffAt (j.open_source.mem_nhds (all x))
  · intro x
    have t := j.open_target.mem_nhds (j.map_source (all x))
    exact ⟨j.symm,si.contMDiffAt t,j.left_inv (all x),Eventually.mono t (fun y hy => j.right_inv hy),
      Eventually.of_forall fun y => j.left_inv (all y)⟩
  · rintro _ ⟨x,rfl⟩
    exact sub (j.map_source (all x))

namespace Strip
open Exterior Band
variable {S W : Type*} [TopologicalSpace S] [TopologicalSpace W]
  [ChartedSpace V S] [ChartedSpace (Euc 4) W]
  {f : C(S,W)} {g : C(Round,W)} {U : Set W} {j : V → S} {q : Round}
  (B : Strip f g U j (pole q))

variable (hj : Function.Injective j) (ej : Patch.Etale (n:=2) j)
    (hf : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (hg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)

include ej hf hg in
theorem model_full (x : V) : FullAt V (Euc 4) B.model x := by
  by_cases i : ‖x‖ < 1
  · have h := cap_etale q B.pos'
    have a : FullAt V V (cap q B.b) x := ⟨h.smooth _,h.injective x⟩
    apply ((FullAt.embedding hg _).comp a).congr
    filter_upwards [continuous_norm.continuousAt (x:=x) |>.eventually (gt_mem_nhds i)]
      with y hy using B.model_cap (le_of_lt hy)
  by_cases o : 2 < ‖x‖
  · have h := B.site_etale ej
    have a : FullAt V V B.site x := ⟨h.smooth _,h.injective x⟩
    apply ((FullAt.embedding hf _).comp a).congr
    filter_upwards [continuous_norm.continuousAt (x:=x) |>.eventually (lt_mem_nhds o)]
      with y hy using B.model_outer (le_of_lt hy)
  have a : 1/2 < ‖x‖ := by linarith
  have b : ‖x‖ < 3 := by linarith
  apply ((regular_full (B.reg _ (neck_block a.le b.le))).comp
    (neck_full (norm_pos_iff.mp (by linarith : 0 < ‖x‖)))).congr
  filter_upwards [(continuous_norm.continuousAt (x:=x)).eventually (Ioo_mem_nhds a b)]
    with y hy using B.model_neck hy.1.le hy.2.le

include hj ej hf hg in
theorem replace_full [T2Space S] (y : S) : FullAt V (Euc 4) B.replace y := by
  by_cases hit : y ∈ range B.site
  · obtain ⟨x,rfl⟩ := hit
    have h := B.site_etale ej
    obtain ⟨k,hk,e,back,_⟩ := h.inverse x
    have hm : FullAt V (Euc 4) B.model (k (B.site x)) := e.symm ▸ B.model_full ej hf hg x
    have inv := FullAt.left hk B.site (h.smooth _) back
    apply (hm.comp inv).congr
    filter_upwards [back] with z hz
    exact (congrArg B.replace (show B.site (k z) = z from hz)).symm.trans (B.replace_site hj _)
  apply (FullAt.embedding hf y).congr
  have hc := ((isCompact_closedBall (0:V) 2).image (B.site_etale ej).smooth.continuous).isClosed
  have skip : y ∉ B.site '' Metric.closedBall (0:V) 2 := fun h => hit (image_subset_range _ _ h)
  filter_upwards [hc.isOpen_compl.mem_nhds skip] with z hz
  by_contra bad
  obtain ⟨x,rfl,hx,_⟩ := B.replace_changed bad
  exact hz ⟨x,by simpa using hx,rfl⟩

variable [T2Space S] [T2Space W] [SecondCountableTopology S] [SecondCountableTopology W]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ W] [CompactSpace S]

include hj ej hf hg in
theorem replace_smooth (dis : Disjoint (range f) (range g)) :
    IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ B.replace := by
  have h := B.replace_full hj ej hf hg
  have sm : ContMDiff (𝓡 2) (𝓡 4) ∞ B.replace := fun y => (h y).smooth
  refine ⟨?_,(sm.continuous.isClosedEmbedding (B.replace_inj hf.isEmbedding.injective
    hg.isEmbedding.injective dis)).isEmbedding⟩
  apply IsImmersionOfComplement.isImmersion (F:=V)
  intro y
  exact External.interior_rank (𝓡 2) (𝓡 4) V (by simp [V,Euc]) _ y
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall sm) (h y).rank

end Strip
end SurfaceConcordance.Handle
