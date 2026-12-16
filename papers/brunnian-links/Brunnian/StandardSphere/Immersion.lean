module

public import Brunnian.StandardSphere.Inverse
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The immersion criterion for finite-dimensional manifolds

If a smooth map has a smooth local left inverse at every point, one
can construct the adapted charts required by Mathlib's immersion
definition. The complement can be chosen uniformly by dimension.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardSphere.Normal
open Set Function Topology Filter Manifold
open scoped Manifold ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {g : N → M} {x : M}

theorem chart_retraction
    (c : OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph N F)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ N)
    (hx : x ∈ c.source) (hy : f x ∈ d.source)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hg : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ g (f x))
    (hl : g ∘ f =ᶠ[𝓝 x] id) :
    ∃ U, IsOpen U ∧ c x ∈ U ∧ ContDiffOn ℝ ∞ (d ∘ f ∘ c.symm) U ∧
      LeftInverse (fderiv ℝ (c ∘ g ∘ d.symm) ((d ∘ f ∘ c.symm) (c x)))
        (fderiv ℝ (d ∘ f ∘ c.symm) (c x)) := by
  let U := c.target ∩ (f ∘ c.symm) ⁻¹' d.source
  have hs := hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc)
  have ho : IsOpen U := hs.continuousOn.isOpen_inter_preimage c.open_target d.open_source
  have hu : c x ∈ U := by
    refine ⟨c.map_source hx,?_⟩
    change f (c.symm (c x)) ∈ d.source
    rwa [c.left_inv hx]
  have hp : ContDiffOn ℝ ∞ (d ∘ f ∘ c.symm) U :=
    ((contMDiffOn_of_mem_maximalAtlas hd).comp' hs).contDiffOn
  refine ⟨U,ho,hu,hp,split_derivative
    ((hp.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)) ?_ ?_⟩
  · have eg : g (f x) = x := hl.eq_of_nhds
    have hd' := contMDiffAt_symm_of_mem_maximalAtlas hd (d.map_source hy)
    have hgd : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (g ∘ d.symm) (d (f x)) := by
      refine ContMDiffAt.comp _ ?_ hd'
      rwa [d.left_inv hy]
    have hcgd : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (c ∘ g ∘ d.symm) (d (f x)) := by
      refine ContMDiffAt.comp _ ?_ hgd
      rw [comp_apply,d.left_inv hy,eg]
      exact contMDiffAt_of_mem_maximalAtlas hc hx
    rw [comp_apply,comp_apply,c.left_inv hx]
    exact hcgd.contDiffAt.differentiableAt (by simp)
  · have tend := (c.symm.continuousAt (c.map_source hx)).tendsto
    rw [c.left_inv hx] at tend
    filter_upwards [ho.mem_nhds hu,tend.eventually hl] with y hy he
    change c (g (d.symm (d (f (c.symm y))))) = y
    rw [d.left_inv (show f (c.symm y) ∈ d.source from hy.2),
      show g (f (c.symm y)) = c.symm y from he,c.right_inv hy.1]

/-- The adapted charts of an immersion give a smooth local left inverse. -/
theorem inverse_germ (hf : IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (x : M) :
    ∃ U : Set N, IsOpen U ∧ f x ∈ U ∧ ∃ g : N → M,
      ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ g U ∧ g ∘ f =ᶠ[𝓝 x] id := by
  have h := (hf.isImmersionAt x).isImmersionAtOfComplement_complement
  let c := h.domChart
  let d := h.codChart
  let p := Prod.fst ∘ h.equiv.symm
  have key (z : M) (hz : z ∈ c.source) : p (d (f z)) = c z := by
    have ht : c z ∈ (c.extend 𝓘(ℝ, E)).target := by
      rw [OpenPartialHomeomorph.extend_target]
      exact ⟨c.map_source hz,c z,rfl⟩
    have e : d (f (c.symm (c z))) = h.equiv (c z,0) := h.writtenInCharts ht
    rw [c.left_inv hz] at e
    rw [e]
    exact congrArg Prod.fst (h.equiv.symm_apply_apply (c z,0))
  have hs : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (p ∘ d) d.source :=
    (contDiff_fst.comp h.equiv.symm.contDiff).contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)
  refine ⟨d.source ∩ (p ∘ d) ⁻¹' c.target,
    hs.continuousOn.isOpen_inter_preimage d.open_source c.open_target,
    ⟨h.mem_codChart_source,?_⟩,c.symm ∘ p ∘ d,
    (contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp' hs,?_⟩
  · change p (d (f x)) ∈ c.target
    rw [key x h.mem_domChart_source]
    exact c.map_source h.mem_domChart_source
  · filter_upwards [c.open_source.mem_nhds h.mem_domChart_source] with y hy
    change c.symm (p (d (f y))) = y
    rw [key y hy,c.left_inv hy]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]

abbrev Complement (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ E))

theorem immersion_at (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hg : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ g (f x)) (hl : g ∘ f =ᶠ[𝓝 x] id) :
    IsImmersionAtOfComplement (Complement E F) 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  let c := chartAt E x
  let d := chartAt F (f x)
  have hx : x ∈ c.source := mem_chart_source _ _
  have hy : f x ∈ d.source := mem_chart_source _ _
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ N := IsManifold.chart_mem_maximalAtlas (f x)
  obtain ⟨U,ho,hu,hp,split⟩ := chart_retraction c d hc hd hx hy hf hg hl
  let p := d ∘ f ∘ c.symm
  let B := fderiv ℝ (c ∘ g ∘ d.symm) (p (c x))
  have der := ((hp.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨j,hj,sj,si,eq⟩ := straighten ho hu hp der split
  obtain ⟨W,sub,hw,hwx⟩ := mem_nhds_iff.mp eq
  let c' := (c.symm.restrOpen W hw).symm
  let d' := d.trans j
  have hc' : c' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas hc).mono (fun _ h => h.1)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left
  have hd' : d' ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ N :=
    d'.mem_maximalAtlas_of_contMDiffOn
      (sj.contMDiffOn.comp' (contMDiffOn_of_mem_maximalAtlas hd))
      ((contMDiffOn_symm_of_mem_maximalAtlas hd).comp' si.contMDiffOn)
  have hdy : f x ∈ d'.source := by
    refine ⟨hy,?_⟩
    rwa [comp_apply,comp_apply,c.left_inv hx] at hj
  have hK : IsImmersionAtOfComplement (Kernel B) 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
    refine IsImmersionAtOfComplement.mk_of_continuousAt hf.continuous.continuousAt
      (splitting split) c' d' ⟨hx,hwx⟩ hdy hc' hd' ?_
    intro u hu
    rw [OpenPartialHomeomorph.extend_target] at hu
    have ht : u ∈ c'.target := hu.1
    exact sub ht.2
  have rank : Module.finrank ℝ (E × Kernel B) = Module.finrank ℝ F :=
    (splitting split).toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at rank
  have dim : Module.finrank ℝ (Kernel B) = Module.finrank ℝ (Complement E F) := by
    rw [finrank_euclideanSpace_fin]
    omega
  exact hK.trans_F (ContinuousLinearEquiv.ofFinrankEq dim)

theorem immersion (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hl : ∀ x, ∃ g, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id) :
    IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := by
  have h : IsImmersionOfComplement (Complement E F) 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := by
    intro x
    obtain ⟨g,hg,he⟩ := hl x
    exact immersion_at hf hg he
  exact h.isImmersion

end Brunnian.StandardSphere.Normal
