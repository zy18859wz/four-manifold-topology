module

public import Brunnian.Appendix.PairChart

/-!
# A smooth local normal form for the whole support

A component is an embedded sphere. Its immersion chart has a
two-dimensional complement, and a small neighborhood sees only the
part of this component parametrized by the chosen source chart.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Appendix
open Set Function Topology Filter Metric Manifold
open scoped Manifold ContDiff

variable {n m : ℕ} {L : Link n m} {i : Fin m}

namespace Link

/-- The complement in the immersion normal form has real dimension two. -/
theorem normal_immersion (L : Link n m) (i : Fin m) (x : S n) :
    IsImmersionAtOfComplement (ℝ × ℝ) (𝓡 n) (𝓡 (n + 2)) ∞ (L.param i) x := by
  have atX := (L.embedded i).isImmersion.isImmersionAt x
  let F := atX.complement
  have h := atX.isImmersionAtOfComplement_complement
  let _ : FiniteDimensional ℝ (E n × F) := h.equiv.symm.toLinearEquiv.finiteDimensional
  let _ : FiniteDimensional ℝ F :=
    FiniteDimensional.of_surjective (LinearMap.snd ℝ (E n) F) LinearMap.snd_surjective
  have eq : Module.finrank ℝ (E n × F) = Module.finrank ℝ (E (n + 2)) :=
    h.equiv.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin] at eq
  have dim : Module.finrank ℝ F = Module.finrank ℝ (ℝ × ℝ) := by
    rw [Module.finrank_prod,Module.finrank_self]
    omega
  exact h.trans_F (ContinuousLinearEquiv.ofFinrankEq dim)

/-- Near a component point the support is covered by any prescribed
open parameter neighborhood of that point. -/
theorem isolate_param (L : Link n m) (i : Fin m) (x : S n)
    {U : Set (S n)} (hu : IsOpen U) (hx : x ∈ U) :
    ∀ᶠ p in 𝓝 (L.param i x), p ∈ L.support → p ∈ L.param i '' U := by
  obtain ⟨V,hV,eV⟩ := (L.embedded i).isEmbedding.isInducing.isOpen_iff.mp hu
  let R := ⋃ j : {j // j ≠ i}, L.component j
  have hr : IsClosed R := isClosed_iUnion_of_finite (fun j => L.component_closed j)
  have hp : L.param i x ∈ Rᶜ := by
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact j.property (index_unique hj ⟨x,rfl⟩)
  filter_upwards [hV.mem_nhds (show L.param i x ∈ V from eV.ge hx),
    hr.isOpen_compl.mem_nhds hp] with p pv pr
  intro h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  have e : j = i := by
    by_contra ne
    exact pr (mem_iUnion.mpr ⟨⟨j,ne⟩,hj⟩)
  subst j
  obtain ⟨y,rfl⟩ := hj
  exact ⟨y,eV.le pv,rfl⟩

/-- In a maximal smooth chart, membership in the full support near
the chosen point is exactly vanishing of the two normal coordinates. -/
theorem normal_form_at {p : S (n + 2)} (hp : p ∈ L.component i) :
    ∃ (e : Model n ≃L[ℝ] E (n + 2))
      (c : OpenPartialHomeomorph (S (n + 2)) (E (n + 2))),
      c ∈ IsManifold.maximalAtlas (𝓡 (n + 2)) ∞ (S (n + 2)) ∧ p ∈ c.source ∧
      (e.symm (c p)).2 = 0 ∧
      ∀ᶠ y in 𝓝 (c p), c.symm y ∈ L.support ↔ (e.symm y).2 = 0 := by
  obtain ⟨x,rfl⟩ := hp
  have h := L.normal_immersion i x
  let d := h.domChart
  let c := h.codChart
  let e := h.equiv
  have hx : x ∈ d.source := h.mem_domChart_source
  have hfx : L.param i x ∈ c.source := h.mem_codChart_source
  have key (u : E n) (hu : u ∈ d.target) :
      c (L.param i (d.symm u)) = e (u,0) := by
    have ht : u ∈ (d.extend (𝓡 n)).target := by
      rw [OpenPartialHomeomorph.extend_target]
      exact ⟨hu,u,rfl⟩
    exact h.writtenInCharts ht
  have local_eq (z : S n) (hz : z ∈ d.source) : e.symm (c (L.param i z)) = (d z,0) := by
    have he := key _ (d.map_source hz)
    rw [d.left_inv hz] at he
    rw [he,e.symm_apply_apply]
  refine ⟨e,c,h.codChart_mem_maximalAtlas,hfx,congrArg Prod.snd (local_eq x hx),?_⟩
  have ht := c.map_source hfx
  have hs := L.isolate_param i x d.open_source hx
  have hc : ContinuousAt c.symm (c (L.param i x)) :=
    c.symm.continuousAt ht
  have hi : ∀ᶠ y in 𝓝 (c (L.param i x)), c.symm y ∈ L.support →
      c.symm y ∈ L.param i '' d.source := by
    have k := hc.tendsto
    rw [c.left_inv hfx] at k
    exact k.eventually hs
  have hd : ∀ᶠ y in 𝓝 (c (L.param i x)), (e.symm y).1 ∈ d.target := by
    apply (continuous_fst.comp e.symm.continuous).continuousAt.preimage_mem_nhds
    apply d.open_target.mem_nhds
    rw [comp_apply,local_eq x hx]
    exact d.map_source hx
  filter_upwards [c.open_target.mem_nhds ht,hi,hd] with y hy hi hd
  constructor
  · intro hs
    obtain ⟨z,hz,he⟩ := hi hs
    have hzy : c (L.param i z) = y := he ▸ c.right_inv hy
    rw [← hzy,local_eq z hz]
  · intro hs
    let z := d.symm (e.symm y).1
    have hz := h.mapsto_domChart_source_codChart_source (d.map_target hd)
    have he : c (L.param i z) = y := by
      rw [show c (L.param i z) = e ((e.symm y).1,0) from key _ hd,← hs]
      exact e.apply_symm_apply y
    refine mem_iUnion.mpr ⟨i,z,?_⟩
    rw [← he,c.left_inv hz]

end Link
end Brunnian.Appendix
