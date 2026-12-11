import SurfaceConcordance.BandSixAtlas

/-! The sheared slabs are genuine smooth product neighbourhoods in the
constructed product atlas. Their inverse uses a real branch on a germ. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]

attribute [local instance] angularAtlas angularManifold productAtlas productManifold

theorem scale_open (u : Scale) : IsOpenMap u := by
  intro V op
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  have hv : V ∈ 𝓝 (u.back (u x)) := by rw [u.inv]; exact op.mem_nhds hx
  filter_upwards [(u.localInv x).1.continuousAt.preimage_mem_nhds hv,
    (u.localInv x).2] with y hy e using ⟨u.back y,hy,e⟩

def level (n : ℕ) (t : ℝ) := height n + radius t
theorem level_mem (n : ℕ) (t : ℝ) : level n t ∈ Ico (-1/4:ℝ) (-1/4+1) := by
  have h : radius t ∈ Metric.ball (0:ℝ) (1/8) := Scale.small_mem _ _ _
  rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_lt] at h
  unfold level
  exact ⟨by linarith [height_pos n],by linarith [height_bound n]⟩

theorem level_open (n : ℕ) : IsOpenMap (angle ∘ level n) :=
  (AddCircle.isCoveringMap_coe (1:ℝ)).isOpenMap.comp
    ((Homeomorph.addLeft (height n)).isOpenMap.comp (scale_open radius))

theorem level_inj (n : ℕ) : Function.Injective (angle ∘ level n) := by
  intro t s e
  have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=1) (level_mem n t) (level_mem n s)).mp e
  exact radius.inj (add_left_cancel eq)

variable (H : C(N,ℝ)) (n : ℕ)

theorem tube_open : IsOpenEmbedding (tube H n) := by
  refine .of_continuous_injective_isOpenMap (tube H n).continuous ?_
    ((shift H 1).isOpenMap.comp ((Homeomorph.refl N).isOpenMap.prodMap (level_open n)))
  intro z w h
  have eq := (shift H 1).injective h
  exact Prod.ext (congrArg (Prod.fst (β:=Ang)) eq) (level_inj n (congrArg Prod.snd eq))

def tubeHeight (z : N × ℝ) := level n z.2 - H z.1
theorem tube_formula (z : N × ℝ) : tube H n z = (z.1,angle (tubeHeight H n z)) := by
  change (z.1,angle (level n z.2) - angle (1*H z.1)) = _
  rw [one_mul,tubeHeight]
  exact Prod.ext rfl (AddCircle.coe_sub _ _ _).symm

def inverseHeight (z : N × Ang) : ℝ := if h : z ∈ range (tube H n) then h.choose.2 else 0

theorem inverseHeight_tube (z : N × ℝ) : inverseHeight H n (tube H n z) = z.2 := by
  have h := mem_range_self (f:=tube H n) z
  simp only [inverseHeight,dite_eq_left h,(tube_open H n).injective h.choose_spec]

variable [ChartedSpace (Euc 3) N] (hs : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ H)

include hs in
theorem tubeHeight_smooth : ContMDiff pm 𝓘(ℝ,ℝ) ∞ (tubeHeight H n) := by
  have r : ContDiff ℝ ∞ (fun t : ℝ => height n + radius t) := contDiff_const.add radius.smooth
  have a : ContDiff ℝ ∞ (fun t : ℝ × ℝ => t.1 - t.2) := by fun_prop
  exact a.contMDiff.comp
    ((r.contMDiff.comp contMDiff_snd).prodMk_space (hs.comp contMDiff_fst))

include hs in
theorem tube_smooth : ContMDiff pm (𝓡 4) ∞ (tube H n) := by
  rw [show (tube H n : N × ℝ → N × Ang) = _ from funext (tube_formula H n)]
  exact toEuclidean.comp (contMDiff_fst.prodMk (angle_smooth.comp (tubeHeight_smooth H n hs)))

include hs in
theorem inverseHeight_smooth (z : N × ℝ) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (inverseHeight H n) (tube H n z) := by
  let P := tube H n
  let y := P z
  obtain ⟨q,sq,branch⟩ := real_branch y.2
  have proj : ContMDiff (𝓡 4) (𝓡 3) ∞ (Prod.fst : N × Ang → N) :=
    contMDiff_fst.comp fromEuclidean
  have rot : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (Prod.snd : N × Ang → Ang) :=
    contMDiff_snd.comp fromEuclidean
  have hsnd := (rot.continuous.comp P.continuous).continuousAt (x:=z)
  have he : ∀ᶠ w in 𝓝 z, angle (q (P w).2) = angle (tubeHeight H n w) := by
    filter_upwards [hsnd.eventually branch] with w hw
    exact hw.trans (congrArg Prod.snd (tube_formula H n w))
  obtain ⟨d,hd⟩ := local_lift_translation
    (h:=fun w => q (P w).2) (v:=tubeHeight H n)
    (sq.continuousAt.comp (f:=Prod.snd ∘ P) hsnd) (tubeHeight_smooth H n hs).continuous.continuousAt he
  let a := fun t : ℝ × ℝ => t.1 - d + t.2 - height n
  let g := fun x : N × Ang => a (q x.2,H x.1)
  have hg : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ g y := by
    have v := sq.comp y (f:=Prod.snd) (rot y)
    have u := (hs.comp proj) y
    have b : ContDiff ℝ ∞ a := by unfold a; fun_prop
    exact b.contMDiff.contMDiffAt.comp y ((contMDiffAt_prod_module_iff _).mpr ⟨v,u⟩)
  have gval : ∀ᶠ w in 𝓝 z, g (P w) = radius w.2 := by
    filter_upwards [hd] with w hw
    change q (P w).2 = tubeHeight H n w + d at hw
    change q (P w).2 - d + H w.1 - height n = radius w.2
    rw [hw,tubeHeight,level]
    ring
  have inv : ContDiffAt ℝ ∞ radius.back (g y) := by
    rw [show g y = _ from gval.self_of_nhds]
    exact (radius.localInv _).1
  apply (inv.contMDiffAt.comp y hg).congr_of_eventuallyEq
  change inverseHeight H n =ᶠ[𝓝 (P z)] radius.back ∘ g
  rw [← (tube_open H n).map_nhds_eq z]
  apply eventually_map.mpr
  filter_upwards [gval] with w hw
  change inverseHeight H n (P w) = radius.back (g (P w))
  rw [hw,radius.inv]
  exact inverseHeight_tube _ _ _

include hs in
theorem smooth_product : Nonempty (Band.Product (tube H n)) := by
  refine ⟨tube_open H n,tube_smooth H n hs,Prod.fst,inverseHeight H n,
    fun z => Prod.ext rfl (inverseHeight_tube H n z),?_,inverseHeight_smooth H n hs⟩
  exact fun z => (contMDiff_fst.comp fromEuclidean) _

end SurfaceConcordance.GraphBuild.Separation

