import SurfaceConcordance.RaisedLocus
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Compactness is proved for the whole ordered incidence of an immersion.
In particular the finiteness step here also includes the identity label. -/
noncomputable section
namespace SurfaceConcordance.Raised
open Set Topology Manifold
open scoped ContDiff

section Immersion
variable {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace G N]
  {J : ModelWithCorners ℝ E H} {K : ModelWithCorners ℝ F G} {f : M → N}

theorem immersion_locally_injective (h : IsImmersion J K ∞ f) : IsLocallyInjective f := by
  intro x
  let a := h.isImmersionAt x
  let φ := a.domChart.extend J
  refine ⟨a.domChart.source,a.domChart.open_source,a.mem_domChart_source,?_⟩
  have calc_eq {u : M} (hu : u ∈ a.domChart.source) :
      (a.codChart.extend K) (f u) = a.equiv (φ u,0) := by
    have hs : u ∈ φ.source := by simpa [φ]
    have he := a.writtenInCharts (φ.map_source hs)
    change (a.codChart.extend K) (f (φ.symm (φ u))) = a.equiv (φ u,0) at he
    rwa [φ.left_inv hs] at he
  intro u hu v hv e
  have he := (calc_eq hu).symm.trans
    ((congrArg (a.codChart.extend K) e).trans (calc_eq hv))
  exact φ.injOn (by simpa [φ]) (by simpa [φ]) (congrArg Prod.fst (a.equiv.injective he))
end Immersion

section Compact
variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y] [T2Space Y] (B : C(M,Y))

theorem closed_ordered (loc : IsLocallyInjective B) :
    IsClosed {z : M × M | z.1 ≠ z.2 ∧ B z.1 = B z.2} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  by_cases e : z.1 = z.2
  · obtain ⟨U,op,hx,inj⟩ := loc z.1
    refine ⟨U ×ˢ U,?_,op.prod op,hx,e ▸ hx⟩
    intro w hw bad
    exact bad.1 (inj hw.1 hw.2 bad.2)
  · exact ⟨{v | B v.1 ≠ B v.2},fun _ n b => n b.2,
      isOpen_ne_fun (B.continuous.comp continuous_fst) (B.continuous.comp continuous_snd),
      fun h => hz ⟨e,h⟩⟩

theorem compact_ordered [CompactSpace M] (loc : IsLocallyInjective B) :
    CompactSpace (OrderedDouble B) :=
  isCompact_iff_compactSpace.mp (closed_ordered B loc).isCompact

theorem finite_double [CompactSpace M] (loc : IsLocallyInjective B)
    [DiscreteTopology (OrderedDouble B)] :
    Finite (OrderedDouble B) ∧ Finite (UnorderedDouble B) := by
  letI := compact_ordered B loc
  letI : Finite (OrderedDouble B) := finite_of_compact_of_discrete
  exact ⟨inferInstance,Finite.of_surjective forgetOrder Quotient.mk_surjective⟩
end Compact

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] [T2Space X] [CompactSpace M]
    (A : C(M,X × I)) (h : C(M,ℝ))

theorem finite_zeroes (s : Small h) (loc : IsLocallyInjective (map A h)) (isolated : IsDiscrete (zeroes A h)) :
    (zeroes A h).Finite ∧ Finite (UnorderedDouble (map A h)) ∧
      Finite (UnorderedDouble (circleMap A h)) := by
  letI := compact_ordered (map A h) loc
  letI := (ordered A h).compactSpace
  have hs := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (zeroes A h))).finite isolated
  letI := hs.to_subtype
  letI : Finite (OrderedDouble (map A h)) := Finite.of_equiv _ (ordered A h).toEquiv.symm
  letI : Finite (OrderedDouble (circleMap A h)) := Finite.of_equiv _ (orderedCircle A h s).toEquiv.symm
  exact ⟨hs,Finite.of_surjective forgetOrder Quotient.mk_surjective,
    Finite.of_surjective forgetOrder Quotient.mk_surjective⟩


/-- A simple zero is isolated. The chart need only be specified near
the zero in question, and the derivative is taken in that chart. -/
theorem discrete_zeroes
    (regular : ∀ q ∈ zeroes A h, ∃ e : OpenPartialHomeomorph (OrderedDouble A) ℝ,
      q ∈ e.source ∧ ∃ a : ℝ, a ≠ 0 ∧ HasDerivAt (delta A h ∘ e.symm) a (e q)) :
    IsDiscrete (zeroes A h) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro q hq
  obtain ⟨e,he,a,ha,d⟩ := regular q hq
  have hd : ∀ᶠ t in 𝓝[≠] (e q), (delta A h ∘ e.symm) t ≠ 0 := d.eventually_ne ha
  have local_zero : ∀ᶠ r in 𝓝 q, r ∈ zeroes A h → r = q := by
    filter_upwards [e.open_source.mem_nhds he,
      (e.continuousAt he).eventually (eventually_nhdsWithin_iff.mp hd)] with r hr h
    intro z
    by_contra n
    apply h (show e r ≠ e q from fun E => n (e.injOn hr he E))
    rw [Function.comp_apply,e.left_inv hr]
    exact z
  obtain ⟨U,hu,op,mem⟩ := mem_nhds_iff.mp local_zero
  exact ⟨U,op,Set.Subset.antisymm (fun _ h => hu h.1 h.2) (singleton_subset_iff.mpr ⟨mem,hq⟩)⟩

end SurfaceConcordance.Raised
