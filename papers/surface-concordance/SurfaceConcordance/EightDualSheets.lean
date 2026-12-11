import SurfaceConcordance.SevenStabLift
import SurfaceConcordance.EightUniformTrace

/-! After Lemma 2.14. The entire component through an arbitrary point
over the dual is a single lifted copy. No normal framing enters. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Set Topology Manifold Exterior GraphBuild.Stabilize
open scoped Manifold ContDiff Classical
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E X S : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace S]
    (p : C(E,X)) (hp : IsCoveringMap (p : E → X)) (d : C(S,X))

include hp in
theorem whole_sheet [PreconnectedSpace S] (hd : IsEmbedding d)
    (j : C(S,E)) (proj : (p : E → X) ∘ j = d) (x : S) :
    range j = connectedComponentIn (p ⁻¹' range d) (j x) := by
  have inside : range j ⊆ p ⁻¹' range d := by
    rintro _ ⟨y,rfl⟩
    exact ⟨y,(congrFun proj y).symm⟩
  refine Subset.antisymm ((isPreconnected_range j.continuous).subset_connectedComponentIn
    (mem_range_self x) inside) ?_
  let K := connectedComponentIn (p ⁻¹' range d) (j x)
  letI : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  let k₀ : K := ⟨j x,mem_connectedComponentIn (inside (mem_range_self x))⟩
  let a : C(K,range d) := ⟨fun y => ⟨p y.val,connectedComponentIn_subset (p ⁻¹' range d) (j x) y.property⟩,
    (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let u := hd.toHomeomorph
  let f : C(K,S) := ⟨fun y => u.symm (a y),u.symm.continuous.comp a.continuous⟩
  have eq (y : K) : d (f y) = p y.val := congrArg Subtype.val (u.apply_symm_apply (a y))
  have base : f k₀ = x := hd.injective ((eq k₀).trans (congrFun proj x))
  have unique : (j : S → E) ∘ f = (Subtype.val : K → E) :=
    hp.eq_of_comp_eq (j.continuous.comp f.continuous) continuous_subtype_val
      (funext fun y => (congrFun proj (f y)).trans (eq y)) k₀ (congrArg j base)
  exact fun y hy => ⟨f ⟨y,hy⟩,congrFun unique ⟨y,hy⟩⟩

include hp in
theorem sphere_component [SimplyConnectedSpace S] [LocallyPathConnectedSpace S]
    (hd : IsEmbedding d) (e : E) (he : p e ∈ range d) :
    ∃ j : C(S,E), (p : E → X) ∘ j = d ∧ IsEmbedding j ∧
      range j = connectedComponentIn (p ⁻¹' range d) e := by
  obtain ⟨x,hx⟩ := he
  obtain ⟨j,⟨jx,proj⟩,_⟩ := hp.existsUnique_continuousMap_lifts d x e hx.symm
  refine ⟨j,proj,?_,?_⟩
  · apply IsEmbedding.of_comp j.continuous p.continuous
    rwa [proj]
  · rw [← jx]
    exact whole_sheet p hp d hd j proj x

include hp in
theorem smooth_sphere_component [SimplyConnectedSpace S] [LocallyPathConnectedSpace S]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) E] [ChartedSpace (Euc 4) X]
    (dp : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ p)
    (hd : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d) (e : E) (he : p e ∈ range d) :
    ∃ j : C(S,E), (p : E → X) ∘ j = d ∧ IsEmbedding j ∧ ContMDiff (𝓡 2) (𝓡 4) ∞ j ∧
      range j = connectedComponentIn (p ⁻¹' range d) e := by
  obtain ⟨j,proj,emb,whole⟩ := sphere_component p hp d hd.isEmbedding e he
  refine ⟨j,proj,emb,?_,whole⟩
  intro z
  have h := dp (j z)
  have sm : ContMDiff (𝓡 2) (𝓡 4) ∞ ((p : E → X) ∘ j) := proj.symm ▸ hd.contMDiff
  apply (h.contMDiffAt_localInverse.comp z (f:=(p : E → X) ∘ j) (sm z)).congr_of_eventuallyEq
  filter_upwards [j.continuous.continuousAt.eventually h.localInverse_eventuallyEq_left]
    with u hu using hu.symm

end SurfaceConcordance.Geometric
