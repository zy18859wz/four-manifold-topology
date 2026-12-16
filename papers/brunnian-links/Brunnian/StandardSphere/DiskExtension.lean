module

public import Brunnian.StandardSphere.DiskNeighborhood
public import Brunnian.StandardSphere.DiskRadial
public import Brunnian.StandardSphere.Immersion

/-!
# Smooth embeddings extending a disk image

The inverse is needed only on the closed disk. The composition with a
smooth extension of that inverse has invertible derivative up to the
boundary. This gives smooth embedding data on a larger ball.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardSphere.Normal
open Set Function Topology Metric Filter Manifold
open scoped ContDiff Manifold

variable {E F M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
    [ChartedSpace F M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]
    {f : E → M} {g : M → E} {U : Set E}

/-- Reparametrize an embedding near a closed disk by all of its model
space. Both the disk image and its boundary image are retained. -/
theorem disk_extension (ho : IsOpen U) (hu : closedBall 0 1 ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f U)
    (hg : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ g)
    (he : LeftInvOn g f (closedBall 0 1)) :
    ∃ a : E → M, IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ a ∧
      a '' closedBall 0 1 = f '' closedBall 0 1 ∧
      a '' Metric.sphere 0 1 = f '' Metric.sphere 0 1 := by
  obtain ⟨r,hr,hsub,hinj,loc⟩ := inverse_near_ball ho hu
    (hg.comp_contMDiffOn hf).contDiffOn he
  obtain ⟨q,qs,qt,sq,si,disk,boundary⟩ := compression E hr
  have src (x : E) : x ∈ q.source := qs.ge trivial
  have sub (x : E) : q x ∈ closedBall 0 r :=
    ball_subset_closedBall (qt.le (q.map_source (src x)))
  have sf := hf.comp_contMDiff sq.contMDiff (fun x => hsub (sub x))
  refine ⟨f ∘ q,⟨immersion sf ?_,?_⟩,by rw [image_comp,disk],by rw [image_comp,boundary]⟩
  · intro x
    obtain ⟨j,hj,hx,_,sj⟩ := loc _ (sub x)
    have htarget : g ((f ∘ q) x) ∈ j.target := by
      change (g ∘ f) (q x) ∈ j.target
      rw [← hj]
      exact j.map_source hx
    have htarget' : (j.symm ∘ g) ((f ∘ q) x) ∈ q.target := by
      change j.symm ((g ∘ f) (q x)) ∈ q.target
      rw [← hj,j.left_inv hx]
      exact q.map_source (src x)
    refine ⟨q.symm ∘ j.symm ∘ g,?_,?_⟩
    · exact (si.contMDiffOn.contMDiffAt (q.open_target.mem_nhds htarget')).comp _
        ((sj.contMDiffOn.contMDiffAt (j.open_target.mem_nhds htarget)).comp _ (hg _))
    · filter_upwards [(j.open_source.preimage sq.continuous).mem_nhds hx] with y hy
      change q.symm (j.symm ((g ∘ f) (q y))) = y
      rw [← hj,j.left_inv hy,q.left_inv (src y)]
  · let D := closedBall (0 : E) r
    let _ : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let k : E → D := fun x => ⟨q x,sub x⟩
    have emb : IsEmbedding k :=
      IsEmbedding.subtypeVal.of_comp_iff.mp (q.isOpenEmbedding qs).isEmbedding
    have inj : Injective (fun x : D => f x.val) := by
      intro x y e
      exact Subtype.ext (hinj x.property y.property (congrArg g e))
    exact ((hf.continuousOn.mono hsub).domRestrict.isClosedEmbedding inj).isEmbedding.comp emb

end Brunnian.StandardSphere.Normal
