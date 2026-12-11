import SurfaceConcordance.BlockGeometry

/-! Pulling back a positive smooth atlas by a local homeomorphism.
The transitions upstairs are open restrictions of transitions downstairs. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Geometric Topology Set
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem ClosedOriented.pullback {n : ℕ} {E S : Type} [TopologicalSpace E]
    [TopologicalSpace S] [SecondCountableTopology E] (o : ClosedOriented n S)
    (p : E → S) (hp : IsLocalHomeomorph p) : ClosedOriented n E := by
  obtain ⟨_,ch,m,⟨a⟩⟩ := o
  letI := ch
  letI := m
  choose c hc hc' using fun x : E => a.covers (p x)
  let e : E → OpenPartialHomeomorph E (Euc n) :=
    fun x => (hp.localInverseAt x).symm.trans (c x)
  have ef (x y : E) : e x y = c x (p y) := by
    simp [e]
  have es (x y : E) : y ∈ (e x).source ↔
      y ∈ (hp.localInverseAt x).target ∧ p y ∈ (c x).source := by
    simp [e,OpenPartialHomeomorph.trans_source]
  have inv (x : E) (u : Euc n) (hu : u ∈ (e x).target) :
      p ((e x).symm u) = (c x).symm u :=
    hp.apply_localInverseAt_of_mem hu.2
  have src (x : E) : x ∈ (e x).source :=
    (es x x).mpr ⟨hp.self_mem_localInverseAt_target,hc' x⟩
  letI atlasE : ChartedSpace (Euc n) E :=
    ⟨range e,e,src,fun x => ⟨x,rfl⟩⟩
  have eq (x y : E) : EqOn ((e x).symm.trans (e y))
      ((c x).symm.trans (c y)) ((e x).symm.trans (e y)).source := by
    intro u hu
    change e y ((e x).symm u) = c y ((c x).symm u)
    rw [ef,inv x u hu.1]
  have sub (x y : E) : ((e x).symm.trans (e y)).source ⊆
      ((c x).symm.trans (c y)).source := by
    intro u hu
    refine ⟨hu.1.1,?_⟩
    change (c x).symm u ∈ (c y).source
    rw [← inv x u hu.1]
    exact ((es y _).mp hu.2).2
  haveI gg : HasGroupoid E (contDiffGroupoid ∞ (𝓡 n)) := by
    constructor
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    have h := IsManifold.compatible_of_mem_maximalAtlas
        (a.compatible (hc x)) (a.compatible (hc y))
    have ho := ((e x).symm.trans (e y)).open_source
    apply (contDiffGroupoid ∞ (𝓡 n)).mem_of_eqOnSource (closedUnderRestriction' h ho)
    refine ⟨?_,eq x y⟩
    rw [OpenPartialHomeomorph.restr_source' _ _ ho, inter_eq_right.mpr (sub x y)]
  haveI sm : IsManifold (𝓡 n) ∞ E := IsManifold.mk' _ _ _
  refine ⟨inferInstance,atlasE,sm,⟨⟨range e,IsManifold.subset_maximalAtlas,
      fun x => ⟨_,⟨x,rfl⟩,src x⟩,?_⟩⟩⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ z hx hy
  have hz : e x z ∈ ((e x).symm.trans (e y)).source :=
    ⟨(e x).map_source hx,by change (e x).symm (e x z) ∈ (e y).source; rw [(e x).left_inv hx]; exact hy⟩
  have he : e y ∘ (e x).symm =ᶠ[𝓝 (e x z)] c y ∘ (c x).symm :=
    (eq x y).eventuallyEq_of_mem (((e x).symm.trans (e y)).open_source.mem_nhds hz)
  rw [he.fderiv_eq,ef]
  exact a.positive _ (hc x) _ (hc y) (p z) ((es x _).mp hx).2 ((es y _).mp hy).2
end SurfaceConcordance.GraphBuild

