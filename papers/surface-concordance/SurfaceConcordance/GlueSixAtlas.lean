import SurfaceConcordance.FamilyCover

/-! An actual smooth atlas for a covering. No smoothness of the total
space or of any lift is part of the input. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open Manifold

theorem smooth_cover {W E : Type*} [TopologicalSpace W] [TopologicalSpace E]
    [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]
    (p : E → W) (hp : IsLocalHomeomorph p) :
    ∃ ch : ChartedSpace (Euc 4) E, letI := ch; IsManifold (𝓡 4) ∞ E ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ p := by
  let c : E → OpenPartialHomeomorph W (Euc 4) := fun x => chartAt (Euc 4) (p x)
  let e : E → OpenPartialHomeomorph E (Euc 4) :=
    fun x => (hp.localInverseAt x).symm.trans (c x)
  have ef (x y : E) : e x y = c x (p y) := by simp [e]
  have es (x y : E) : y ∈ (e x).source ↔
      y ∈ (hp.localInverseAt x).target ∧ p y ∈ (c x).source := by
    simp [e,OpenPartialHomeomorph.trans_source]
  have inv (x : E) (u : Euc 4) (hu : u ∈ (e x).target) :
      p ((e x).symm u) = (c x).symm u := hp.apply_localInverseAt_of_mem hu.2
  have src (x : E) : x ∈ (e x).source :=
    (es x x).mpr ⟨hp.self_mem_localInverseAt_target,mem_chart_source _ _⟩
  letI atlasE : ChartedSpace (Euc 4) E := ⟨range e,e,src,fun x => ⟨x,rfl⟩⟩
  haveI gg : HasGroupoid E (contDiffGroupoid ∞ (𝓡 4)) := by
    constructor
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    have h := IsManifold.compatible_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (n:=∞) (I:=𝓡 4) (p x))
        (IsManifold.chart_mem_maximalAtlas (p y))
    have ho := ((e x).symm.trans (e y)).open_source
    apply (contDiffGroupoid ∞ (𝓡 4)).mem_of_eqOnSource (closedUnderRestriction' h ho)
    have sub : ((e x).symm.trans (e y)).source ⊆ ((c x).symm.trans (c y)).source := by
      intro u hu
      refine ⟨hu.1.1,?_⟩
      change (c x).symm u ∈ (c y).source
      rw [← inv x u hu.1]
      exact ((es y _).mp hu.2).2
    constructor
    · rw [OpenPartialHomeomorph.restr_source' _ _ ho, inter_eq_right.mpr sub]
    · intro u hu
      change e y ((e x).symm u) = c y ((c x).symm u)
      rw [ef,inv x u hu.1]
  haveI sm : IsManifold (𝓡 4) ∞ E := IsManifold.mk' _ _ _
  refine ⟨atlasE,sm,fun x => ?_⟩
  let d := (e x).trans (c x).symm
  have fd : ContMDiffOn (𝓡 4) (𝓡 4) ∞ d d.source :=
    (contMDiffOn_chart_symm (I:=𝓡 4) (x:=p x)).comp
      ((contMDiffOn_chart (I:=𝓡 4) (x:=x)).mono (fun _ hu => hu.1)) (fun _ hu => hu.2)
  have bd : ContMDiffOn (𝓡 4) (𝓡 4) ∞ d.symm d.target :=
    (contMDiffOn_chart_symm (I:=𝓡 4) (x:=x)).comp
      ((contMDiffOn_chart (I:=𝓡 4) (x:=p x)).mono (fun _ hu => hu.1)) (fun _ hu => hu.2)
  refine ⟨⟨d.toPartialEquiv,d.open_source,d.open_target,fd,bd⟩,
    ⟨src x,(e x).map_source (src x) |>.1⟩,?_⟩
  intro y hy
  change p y = (c x).symm (e x y)
  rw [ef,(c x).left_inv ((es x _).mp hy.1).2]

end SurfaceConcordance.Sum.Glue.Six
