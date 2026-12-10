import VIIIUniversalOrientation

/-! On a closed orientable manifold with the given top homology basis,
the remaining global localization condition is exactly the assertion that
the boundary of a coordinate disk bounds in the punctured manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory Topology Set Function Manifold
open scoped Manifold
namespace EmbeddedSurfaces.Geometry.LocalOrientation
open ChartLocalization Rim.History.ProductChartTurn
theorem centered (d : ℕ) (S : ClosedOriented d) (p : S.carrier) :
    ∃ u : C(Fin d → ℝ,S.carrier), IsOpenEmbedding u ∧ u 0=p := by
  let c := chartAt (Euclid d) p
  have hp : c p∈c.target := c.map_source (mem_chart_source _ _)
  obtain ⟨r,hr,within⟩ := Metric.isOpen_iff.mp c.open_target _ hp
  let β := OpenPartialHomeomorph.univBall (c p) r
  let ch := β.trans c.symm
  have full : ch.source=univ := by
    apply eq_univ_of_forall
    intro z
    have s : z∈β.source := by rw [show β.source=univ from OpenPartialHomeomorph.univBall_source (c p) r]; trivial
    refine ⟨s,within ?_⟩
    change β z∈Metric.ball (c p) r
    simpa only [β,OpenPartialHomeomorph.univBall_target _ hr] using β.map_source s
  let l := (PiLp.homeomorph 2 (fun _ : Fin d=>ℝ)).symm
  let u : C(Fin d → ℝ,S.carrier) := ⟨fun z=>ch (l z),(ch.isOpenEmbedding full).continuous.comp l.continuous⟩
  refine ⟨u,(ch.isOpenEmbedding full).comp l.isOpenEmbedding,?_⟩
  change c.symm (β 0) = p
  rw [show β 0=c p from OpenPartialHomeomorph.univBall_apply_zero _ _,c.left_inv (mem_chart_source _ _)]


/-- The top absolute and top local integral homology groups are infinite cyclic
at every point of a positive-dimensional closed oriented manifold. -/
def localCoordinates {k : ℕ} (S : ClosedOriented (k+1)) (p : S.carrier) :
    ℤ ≃ₗ[ℤ] ↑(localH p (k+1)) := by
  apply Classical.choice
  obtain ⟨u,hu,up⟩ := centered _ S p
  subst p
  exact ⟨LinearEquiv.ofBijective _ ((chartBasis k S.carrier) u hu)⟩

theorem localization_iff_boundary_zero {k : ℕ} (S : ClosedOriented (k+1)) (p : S.carrier) :
    Bijective ((puncture p).singularHomologyπ R (k+1)) ↔
      (puncture p).singularHomologyδ R (k+1) k = 0 := by
  let P := puncture p
  let a := P.singularHomologyπ R (k+1)
  let e := localCoordinates S p
  have eqn := (P.singularHomology_exact_relative R (k+1) k).epi_f_iff
  change Epi a ↔ _ at eqn
  rw [←eqn,ModuleCat.epi_iff_surjective]
  constructor
  · exact fun h => h.2
  · intro h
    let l : ℤ →ₗ[ℤ] ℤ := e.symm.toLinearMap.comp (a.hom.comp S.orientation.toLinearMap)
    have sl : Surjective l := e.symm.surjective.comp (h.comp S.orientation.surjective)
    have hl := IsNoetherian.injective_of_surjective_endomorphism l sl
    refine ⟨?_,h⟩
    intro x y same
    apply S.orientation.symm.injective
    apply hl
    change e.symm (a (S.orientation (S.orientation.symm x))) =
      e.symm (a (S.orientation (S.orientation.symm y)))
    simpa only [LinearEquiv.apply_symm_apply] using congrArg e.symm same

theorem globalLocal_iff_links_bound {k : ℕ} (S : ClosedOriented (k+1)) :
    GlobalLocal (k+1) S.carrier ↔ ∀ p : S.carrier,
      (puncture p).singularHomologyδ R (k+1) k = 0 :=
  forall_congr' (localization_iff_boundary_zero S)

/-- It is enough to check the single literal ordered simplex in a chart
at the point, since it generates integral local homology. -/
theorem chart_link_criterion {k : ℕ} (S : ClosedOriented (k+1))
    (u : C(Fin (k+1) → ℝ,S.carrier)) (hu : IsOpenEmbedding u) :
    Bijective ((puncture (u 0)).singularHomologyπ R (k+1)) ↔
      (puncture (u 0)).singularHomologyδ R (k+1) k rfl (orderedClass u hu.injective) = 0 := by
  rw [localization_iff_boundary_zero S]
  let δ := (puncture (u 0)).singularHomologyδ R (k+1) k rfl
  constructor
  · intro h
    rw [h]; rfl
  · intro h
    apply ModuleCat.hom_ext
    ext x
    obtain ⟨a,rfl⟩ := ((chartBasis k S.carrier) u hu).surjective x
    simp only [LinearMap.toSpanSingleton_apply,LinearMap.map_smul]
    have base : (puncture (u 0)).singularHomologyδ R (k+1) k rfl _=0 := h
    rw [show ((puncture (u 0)).singularHomologyδ R (k+1) k rfl).hom (orderedClass u hu.injective)=0 from base]
    rfl

end EmbeddedSurfaces.Geometry.LocalOrientation
#print axioms EmbeddedSurfaces.Geometry.LocalOrientation.localCoordinates
#print axioms EmbeddedSurfaces.Geometry.LocalOrientation.globalLocal_iff_links_bound
#print axioms EmbeddedSurfaces.Geometry.LocalOrientation.chart_link_criterion
