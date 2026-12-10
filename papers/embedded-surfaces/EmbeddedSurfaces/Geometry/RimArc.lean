import EmbeddedSurfaces.Geometry.RimLocal

/-! Every smooth embedding of the line in the slice that is straight at infinity
supplies the local ambient straightening used for surgery. -/

noncomputable section
open Function Set Filter Topology Manifold
open scoped Manifold ContDiff

namespace EmbeddedSurfaces.Geometry.Rim

private def chartDiffeomorph {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (a : OpenPartialHomeomorph M E) (h : a ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M E ∞ where
  toPartialEquiv := a.toPartialEquiv
  open_source := a.open_source
  open_target := a.open_target
  contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas h
  contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas h

/-- Extend a local reparametrization of the straight line by the identity in
the normal plane. Both smoothness checks take place in vector spaces. -/
private def timesNormal (a : PartialDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞) :
    PartialDiffeomorph sliceModel sliceModel Slice Slice ∞ where
  toPartialEquiv := a.toPartialEquiv.prod (PartialEquiv.refl ℂ)
  open_source := a.open_source.prod isOpen_univ
  open_target := a.open_target.prod isOpen_univ
  contMDiffOn_toFun := by
    apply ContDiffOn.contMDiffOn
    exact a.contMDiffOn_toFun.contDiffOn.prodMap contDiffOn_id
  contMDiffOn_invFun := by
    apply ContDiffOn.contMDiffOn
    exact a.contMDiffOn_invFun.contDiffOn.prodMap contDiffOn_id

/-- Straightening follows from the smooth immersion charts and real dimension
two of their transverse complement. -/
theorem arc_localForm {k : ℝ → Slice} (hk : IsSmoothEmbedding 𝓘(ℝ, ℝ) sliceModel ∞ k) (t : ℝ) :
    ∃ d : PartialDiffeomorph sliceModel sliceModel Slice Slice ∞,
      straight t ∈ d.source ∧ k =ᶠ[𝓝 t] d ∘ straight := by
  let h := hk.isImmersion.isImmersionAt t
  let w := h.isImmersionAtOfComplement_complement
  letI : FiniteDimensional ℝ (ℝ × h.complement) :=
    FiniteDimensional.of_injective w.equiv.toLinearMap w.equiv.injective
  letI : FiniteDimensional ℝ h.complement :=
    FiniteDimensional.of_injective (LinearMap.inr ℝ ℝ _) LinearMap.inr_injective
  have hdim : Module.finrank ℝ h.complement = Module.finrank ℝ ℂ := by
    have hh := w.equiv.toLinearEquiv.finrank_eq
    change Module.finrank ℝ (ℝ × h.complement) = Module.finrank ℝ (ℝ × ℂ) at hh
    simpa only [Module.finrank_prod, Nat.add_left_cancel_iff] using hh
  let j := w.trans_F (ContinuousLinearEquiv.ofFinrankEq hdim)
  let s := chartDiffeomorph j.domChart j.domChart_mem_maximalAtlas
  let u := chartDiffeomorph j.codChart j.codChart_mem_maximalAtlas
  let d := ((timesNormal s).trans j.equiv.toDiffeomorph.toPartialDiffeomorph).trans u.symm
  have coord (v : ℝ) (hv : v ∈ j.domChart.source) :
      j.codChart (k v) = j.equiv (j.domChart v, 0) := by
    have he := j.writtenInCharts ((j.domChart.extend 𝓘(ℝ, ℝ)).map_source (x := v)
      (by simpa only [OpenPartialHomeomorph.extend_source] using hv))
    change j.codChart (k (j.domChart.symm (j.domChart v))) = j.equiv (j.domChart v, 0) at he
    rwa [j.domChart.left_inv hv] at he
  refine ⟨d, ?_, ?_⟩
  · change ((t ∈ j.domChart.source ∧ (0 : ℂ) ∈ univ) ∧ _ ∈ univ) ∧
      j.equiv (j.domChart t, 0) ∈ j.codChart.target
    rw [← coord t j.mem_domChart_source]
    exact ⟨⟨⟨j.mem_domChart_source, mem_univ _⟩, mem_univ _⟩, j.codChart.map_source j.mem_codChart_source⟩
  · filter_upwards [j.domChart.open_source.mem_nhds j.mem_domChart_source] with v hv
    change k v = j.codChart.symm (j.equiv (j.domChart v, 0))
    rw [← coord v hv, j.codChart.left_inv (j.source_subset_preimage_source hv)]

/-- Pass from the ordinary smooth long-knot input to the arc used in the
replacement without any additional straightening hypothesis. -/
def LongArc.ofEmbedding (k : ℝ → Slice) (hk : IsSmoothEmbedding 𝓘(ℝ, ℝ) sliceModel ∞ k)
    (h : ∀ t, 1 ≤ |t| → k t = straight t) : LongArc where
  arc := k
  injective := hk.isEmbedding.injective
  straightOutside := h
  localForm := arc_localForm hk

end EmbeddedSurfaces.Geometry.Rim
