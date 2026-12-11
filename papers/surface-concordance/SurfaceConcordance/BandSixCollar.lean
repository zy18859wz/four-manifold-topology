import SurfaceConcordance.BandSixTube

/-! Recover the open-patch collar parametrizations directly from a
neighbourhood in the embedded surface, with no additional geometric input. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]

attribute [local instance] angularAtlas angularManifold productAtlas productManifold

open Metric OpenPartialHomeomorph
def planeEquiv : Plane ≃L[ℝ] Euc 2 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Plane,Euc,Module.finrank_prod])

variable [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]

theorem plane_chart (V : Set S) (op : IsOpen V) (y : S) (hy : y ∈ V) :
    ∃ g : Plane → S, Patch.Etale (n:=2) g ∧ y ∈ range g ∧ range g ⊆ V := by
  let c := chartAt (Euc 2) y
  have my : y ∈ c.source := mem_chart_source _ _
  have mem : c.target ∩ c.symm ⁻¹' V ∈ 𝓝 (c y) :=
    inter_mem (c.open_target.mem_nhds (c.map_source my))
      ((c.continuousAt_symm (c.map_source my)).preimage_mem_nhds
        (op.mem_nhds (by rwa [c.left_inv my])))
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp mem
  let u := univBall (c y) r
  have src : u.source = univ := univBall_source _ _
  have tgt : u.target = ball (c y) r := univBall_target _ rp
  have su : ContDiff ℝ ∞ u := contDiff_univBall
  have si : ContDiffOn ℝ ∞ u.symm u.target := by rw [tgt]; exact contDiffOn_univBall_symm
  let g := fun t => c.symm (u (planeEquiv t))
  let k := fun z => planeEquiv.symm (u.symm (c z))
  have hit (t : Plane) : u (planeEquiv t) ∈ u.target := u.map_source (by rw [src]; trivial)
  have ct (t : Plane) : u (planeEquiv t) ∈ c.target ∩ c.symm ⁻¹' V := sub (tgt ▸ hit t)
  have cg (t : Plane) : c (g t) = u (planeEquiv t) := c.right_inv (ct _).1
  have kg (t : Plane) : k (g t) = t := by
    unfold k
    rw [cg,u.left_inv (by rw [src]; trivial),planeEquiv.symm_apply_apply]
  have hsm : ContMDiff 𝓘(ℝ,Plane) (𝓡 2) ∞ g := by
    intro t
    exact ((contMDiffOn_chart_symm (I:=𝓡 2) (x:=y)).contMDiffAt
      (c.open_target.mem_nhds (ct t).1)).comp t (f:=u ∘ planeEquiv)
      ((su.comp planeEquiv.contDiff).contMDiff _)
  refine ⟨g,⟨hsm,?_⟩,⟨0,?_⟩,?_⟩
  · intro t
    have p : g t ∈ c.source := c.map_target (ct _).1
    have m : u.target ∈ 𝓝 (c (g t)) := u.open_target.mem_nhds (by rw [cg]; exact hit t)
    have a : ContMDiffAt (𝓡 2) 𝓘(ℝ,Euc 2) ∞ c (g t) :=
      (contMDiffOn_chart (I:=𝓡 2) (x:=y)).contMDiffAt (c.open_source.mem_nhds p)
    refine ⟨k,planeEquiv.symm.contDiff.contMDiff.contMDiffAt.comp _ (f:=u.symm ∘ c)
      ((si.contDiffAt m).contMDiffAt.comp _ (f:=c) a),kg t,?_,Eventually.of_forall kg⟩
    filter_upwards [c.open_source.mem_nhds p,a.continuousAt.preimage_mem_nhds m] with z hz hz'
    change c.symm (u (planeEquiv (planeEquiv.symm (u.symm (c z))))) = z
    rw [planeEquiv.apply_symm_apply,u.right_inv hz',c.left_inv hz]
  · unfold g
    rw [map_zero,show u 0 = c y from univBall_apply_zero _ _,c.left_inv my]
  · rintro _ ⟨t,rfl⟩
    exact (ct t).2

theorem collar_of_near {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc 4) X]
    {M : Type*} [TopologicalSpace M]
    {e : C(M × ℝ,X)} {f : C(S,X)} {b : Cylinder → M}
    (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (near : NearMiddle e f b) :
    MiddleCollar e f b := by
  obtain ⟨V,op,sub,mid⟩ := near
  intro y hy
  obtain ⟨g,et,⟨u,hu⟩,inside⟩ := plane_chart V op y (sub hy)
  refine ⟨f ∘ g,ef.contMDiff.comp et.smooth,?_,⟨u,congrArg f hu⟩,
    range_comp_subset_range _ _,fun t => mid _ (inside (mem_range_self t))⟩
  intro t
  rw [mfderiv_comp t (ef.contMDiff.mdifferentiable (by simp) _)
    (et.smooth.mdifferentiable (by simp) t)]
  exact (ef.isImmersion.mfderiv_injective (by simp) _).comp (et.injective t)

variable [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N]
    [T2Space S] [T2Space N] [SecondCountableTopology S] [SecondCountableTopology N]
    [CompactSpace S] {f : C(S,N)}

theorem zero_embedding (ef : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (zero f) := by
  have sm : ContMDiff (𝓡 2) (𝓡 4) ∞ (zero f) :=
    toEuclidean.comp (ef.contMDiff.prodMk contMDiff_const)
  have fi : Function.Injective (zero f) := fun x y h =>
    ef.isEmbedding.injective (congrArg (Prod.fst (β:=Ang)) h)
  refine ⟨?_,((zero f).continuous.isClosedEmbedding fi).isEmbedding⟩
  apply IsImmersionOfComplement.isImmersion (F:=Euc 2)
  intro z
  apply External.interior_rank (𝓡 2) (𝓡 4) (Euc 2) (by simp [Euc]) _ z
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint (Eventually.of_forall sm)
  have pr : ContMDiff (𝓡 4) (𝓡 3) ∞ (Prod.fst : N × Ang → N) :=
    contMDiff_fst.comp fromEuclidean
  have he := mfderiv_comp z (pr.mdifferentiable (by simp) (zero f z))
    (sm.mdifferentiable (by simp) z)
  intro u v h
  have c := congrArg (mfderiv (𝓡 4) (𝓡 3) Prod.fst (zero f z)) h
  rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,← he] at c
  exact ef.isImmersion.mfderiv_injective (by simp) z c

end SurfaceConcordance.GraphBuild.Separation
