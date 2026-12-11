import SurfaceConcordance.BandSixRim

/-! The normal chart of a single band supplies the annular coordinates
used for separating all bands with the same boundary. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]

attribute [local instance] angularAtlas angularManifold productAtlas productManifold

variable [ChartedSpace (Euc 3) N] {b : Cylinder → N} {T O : Set N} (d : Normal b T O)

theorem rim_smooth : ContMDiff mc (𝓡 3) ∞ (rimMap d) := by
  intro z
  obtain ⟨u,hu,near⟩ := real_branch z.1
  let q := fun p : Model => ((u p.1,p.2.2),p.2.1)
  have snd : ContMDiffAt mc 𝓘(ℝ,Plane) ∞ (Prod.snd : Model → Plane) z :=
    contMDiff_snd.contMDiffAt
  have parts := (contMDiffAt_prod_module_iff _).mp snd
  have sq : ContMDiffAt mc 𝓘(ℝ,Triple) ∞ q z :=
    (contMDiffAt_prod_module_iff _).mpr
      ⟨(contMDiffAt_prod_module_iff _).mpr ⟨hu.comp z contMDiffAt_fst,parts.2⟩,parts.1⟩
  apply (((rim_etale d).smooth _).comp z sq).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually near] with p hp
  exact congrArg (rimMap d) (Prod.ext hp.symm (Prod.ext rfl rfl))

theorem rim_open : IsOpenEmbedding (rimMap d) :=
  .of_continuous_injective_isOpenMap (rim_smooth d).continuous (rim_inj d)
    (open_from_cover unwind3_smooth.continuous unwind3_surj (rim_etale d).openMap)

def rimChart : OpenPartialHomeomorph N Model :=
  ((rim_open d).toOpenPartialHomeomorph (rimMap d)).symm

theorem coord (x : Model) : rimChart d (rimMap d x) = x :=
  (rim_open d).toOpenPartialHomeomorph_left_inv _

theorem coord_smooth : ContMDiffOn (𝓡 3) mc ∞ (rimChart d) (rimChart d).source := by
  have src : (rimChart d).source = range (rimMap d) :=
    (rim_open d).toOpenPartialHomeomorph_target _
  rw [src]
  rintro _ ⟨z,rfl⟩
  obtain ⟨x,rfl⟩ := unwind3_surj z
  obtain ⟨q,sm,_,r,_⟩ := (rim_etale d).inverse x
  apply ContMDiffAt.contMDiffWithinAt
  apply ((unwind3_smooth _).comp _ sm).congr_of_eventuallyEq
  filter_upwards [r] with p hp
  exact (congrArg (rimChart d) hp).symm.trans (coord d (unwind3 (q p)))

theorem rim_chart [T2Space N] [SecondCountableTopology N] [IsManifold (𝓡 3) ∞ N]
    (orig : NeatBand b T) (o : OrientedAtlas 3 N) (ct : IsClosed T) (Z : Set N)
    (hz : IsClosed Z) (away : Disjoint (b '' strip) Z) :
    ∃ ann : OpenPartialHomeomorph N Model, block ⊆ ann.target ∧
      ContMDiffOn (𝓡 3) mc ∞ ann ann.source ∧ ContMDiffOn mc (𝓡 3) ∞ ann.symm ann.target ∧
      (∀ p ∈ ann.source, p ∈ T ↔ (ann p).2.2 = 0) ∧ Disjoint Z (ann.symm '' block) ∧
      ∀ p ∈ b '' strip ∩ T, p ∈ ann.source ∧ (ann p).2 = 0 := by
  obtain ⟨D⟩ := orig.normal o ct hz.isOpen_compl
    (fun _ hx => disjoint_left.mp away (mem_image_of_mem _ hx))
  have src : (rimChart D).source = range (rimMap D) :=
    (rim_open D).toOpenPartialHomeomorph_target _
  refine ⟨rimChart D,subset_univ _,coord_smooth D,(rim_smooth D).contMDiffOn,?_,?_,?_⟩
  · rw [src]
    rintro _ ⟨z,rfl⟩
    rw [coord]
    exact rim_hit D z
  · apply disjoint_left.mpr
    rintro _ hz ⟨z,_,rfl⟩
    exact D.small _ _ _ hz
  · rw [src]
    rintro _ ⟨⟨⟨x,t⟩,h,rfl⟩,ht⟩
    have ex : ∃ y : Ang, b (x,t) = rimMap D (y,0,0) := by
      rcases (orig.seam _ h).mp ht with ht|ht
      · have et : t = -1 := ht
        subst t
        refine ⟨x+half,?_⟩
        rw [rim_edge]
        exact (orig.fib _ h _ ⟨mem_univ _,by norm_num,le_rfl⟩).mpr
          (.inr (by simp [twist]))
      · have et : t = 1 := ht
        exact ⟨x,by rw [et,rim_edge]⟩
    obtain ⟨y,eq⟩ := ex
    rw [eq,coord]
    exact ⟨mem_range_self _,rfl⟩

end SurfaceConcordance.GraphBuild.Separation
