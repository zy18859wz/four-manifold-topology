import SurfaceConcordance.StraightenInput

/-! IsCircleImmersion can be tested in any
continuous real branch. The reverse implication uses actual covering
charts on AddCircle, so this test is never vacuous. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Manifold Topology Filter
open scoped Manifold ContDiff

/-- Two continuous real lifts of the same germ differ by a fixed translation. -/
theorem local_lift_translation {P : Type*} [TopologicalSpace P] {u : P} {h v : P → ℝ}
    (ch : ContinuousAt h u) (cv : ContinuousAt v u)
    (e : ∀ᶠ z in 𝓝 u, (h z : AddCircle (1:ℝ)) = (v z : AddCircle (1:ℝ))) :
    ∃ d : ℝ, ∀ᶠ z in 𝓝 u, h z = v z + d := by
  let d := h u - v u
  have fixed : (d : AddCircle (1:ℝ)) = 0 := by
    unfold d; rw [AddCircle.coe_sub,e.self_of_nhds,sub_self]
  obtain ⟨U,ho,hu,hi⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).isLocalHomeomorph.isLocallyInjective (h u)
  have hu' : v u + d ∈ U := by simpa [d] using hu
  refine ⟨d,?_⟩
  filter_upwards [e,ch (ho.mem_nhds hu),(cv.add continuousAt_const) (ho.mem_nhds hu')] with z ez hz hz'
  apply hi hz hz'
  change (h z : AddCircle (1:ℝ)) = ↑(v z + d)
  rw [AddCircle.coe_add,fixed,add_zero,ez]

/-- A change of real circle coordinates is a smooth translation. -/
def heightTranslation (d : ℝ) : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞ where
  toFun r := r + d
  invFun r := r - d
  left_inv r := add_sub_cancel_right r d
  right_inv r := sub_add_cancel r d
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

theorem exists_local_angle {P : Type*} [TopologicalSpace P]
    {a : P → AddCircle (1:ℝ)} {u : P} (ha : ContinuousAt a u) :
    ∃ v : P → ℝ, ContinuousAt v u ∧ ∀ᶠ y in 𝓝 u, (v y : AddCircle (1:ℝ)) = a y := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (a u)
  obtain ⟨e,he,eq⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).isLocalHomeomorph x
  have ht : a u ∈ e.target := by rw [← hx,eq]; exact e.map_source he
  refine ⟨e.symm ∘ a,(e.continuousAt_symm ht).comp ha,?_⟩
  filter_upwards [ha (e.open_target.mem_nhds ht)] with y hy
  change QuotientAddGroup.mk (e.symm (a y)) = a y
  rw [eq,e.right_inv hy]

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X]

/-- Equivalently, immersion holds in every local continuous real branch,
including in the boundary charts of both cylinders. -/
theorem isCircleImmersion_iff_branches (C : C(S × I,(X × AddCircle (1:ℝ)) × I)) :
    IsCircleImmersion C ↔
    ∀ u, ∀ v : S × I → ℝ, ContinuousAt v u →
      (∀ᶠ y in 𝓝 u, (v y : AddCircle (1:ℝ)) = (C y).1.2) →
      ContMDiffAt (cyl 2) (raisedModel.prod (𝓡∂ 1)) ∞
        (fun y => (((C y).1.1,v y),(C y).2)) u ∧
      Function.Injective (mfderiv (cyl 2) (raisedModel.prod (𝓡∂ 1))
        (fun y => (((C y).1.1,v y),(C y).2)) u) := by
  constructor
  · intro hc u v cv hv
    obtain ⟨w,hw,sw,iw⟩ := hc u
    obtain ⟨d,hd⟩ := local_lift_translation cv sw.continuousAt.fst.snd
      ((hv.and hw).mono (fun _ h => h.1.trans h.2.symm))
    let T := ((Diffeomorph.refl (𝓡 4) X ∞).prodCongr (heightTranslation d)).prodCongr
      (Diffeomorph.refl (𝓡∂ 1) I ∞)
    let D (a : S × I → ℝ) (y : S × I) := (((C y).1.1,a y),(C y).2)
    have eq : D v =ᶠ[𝓝 u] T ∘ D w := hd.mono fun _ hy => Prod.ext (Prod.ext rfl hy) rfl
    refine ⟨((T.contMDiff _).comp u sw).congr_of_eventuallyEq eq,?_⟩
    let J := raisedModel.prod (𝓡∂ 1)
    have it : Function.Injective (mfderiv J J T (D w u)) :=
      ((IsImmersion.id (I:=J)).comp_diffeomorph T).mfderiv_injective (by simp) _
    change Function.Injective (mfderiv (cyl 2) J (D v) u)
    rw [eq.mfderiv_eq,mfderiv_comp u (T.mdifferentiable (by simp) _) (sw.mdifferentiableAt (by simp))]
    exact (tangentSpaceCast J _ _).injective.comp (it.comp iw)
  · intro hall u
    obtain ⟨v,cv,hv⟩ := exists_local_angle (C.continuous.fst.snd.continuousAt (x:=u))
    exact ⟨v,hv,hall u v cv hv⟩

end SurfaceConcordance.Geometric
