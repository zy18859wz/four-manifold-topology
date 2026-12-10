import VIIIKnotTubeGerm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! A single smooth map with invertible differential along a proper knot
and identity on the tails restricts to an actual embedded tubular chart. -/
noncomputable section
open Set Filter Function Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace EmbeddedSurfaces.Geometry.KnotChoice.LongNeighborhood
open Rim FatLong

private def localChart (f : Slice → Slice) (hf : ContDiff ℝ ∞ f)
    (s : Set Slice) (hs : IsOpen s) (hi : InjOn f s)
    (regular : ∀ x∈s,(fderiv ℝ f x).IsInvertible) :
    PartialDiffeomorph sliceModel sliceModel Slice Slice ∞ := by
  let e := hi.toPartialEquiv f s
  have op : IsOpenMap (s.domRestrict f) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro x
    obtain ⟨T,hT⟩:=regular x x.property
    have der : HasFDerivAt f T.toContinuousLinearMap x := hT.symm ▸ (hf.differentiable (by simp) _).hasFDerivAt
    let d:=hf.contDiffAt.toOpenPartialHomeomorph f der (by simp)
    have hx : x.val∈d.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source der (by simp)
    change 𝓝 (f x) ≤ map (f ∘ Subtype.val) (𝓝 x)
    rw [←Filter.map_map,hs.isOpenEmbedding_subtypeVal.map_nhds_eq]
    exact (d.map_nhds_eq hx).ge
  let b:=OpenPartialHomeomorph.ofContinuousOpenRestrict e hf.continuous.continuousOn op hs
  refine { __:=b,contMDiffOn_toFun:=hf.contMDiff.contMDiffOn,contMDiffOn_invFun:=?_ }
  intro y hy
  obtain ⟨T,hT⟩:=regular (b.symm y) (b.map_target hy)
  have der : HasFDerivAt f T.toContinuousLinearMap (b.symm y) :=
    hT.symm ▸ (hf.differentiable (by simp) _).hasFDerivAt
  exact (b.contDiffAt_symm hy der hf.contDiffAt).contMDiffAt.contMDiffWithinAt

/-- Intersect a uniform narrow strip with the regular locus. The compact
middle has a single injective neighborhood. Tail points outside a larger
compact cylinder cannot collide with the middle there. -/
theorem tubular {a : ℝ→Slice} (ia : Injective a) (f : Slice→Slice) (hf : ContDiff ℝ ∞ f)
    (axis : ∀ t, f (t,0)=a t)
    (regular : ∀ t,(fderiv ℝ f (t,0)).IsInvertible)
    (tail : ∀ t,1≤|t| → ∀ z : ℂ,f (t,z)=(t,z)) : Nonempty (RelativeGerm a) := by
  let C := Icc (-1:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) 1
  have hc : IsCompact C := isCompact_Icc.prod (isCompact_closedBall ..)
  obtain ⟨B,hB⟩ := (hc.image ((continuous_abs.comp (continuous_fst.comp hf.continuous)))).bddAbove
  let R := max 2 (B+1)
  have r2 : 2≤R:=le_max_left .. 
  have rB : B<R:=lt_of_lt_of_le (by linarith) (le_max_right ..)
  let seg:=Icc (-R) R ×ˢ ({0}:Set ℂ)
  have segInj : InjOn f seg := by
    rintro ⟨u,z⟩ ⟨_,hz⟩ ⟨v,w⟩ ⟨_,hw⟩ eqn
    change z=0 at hz; change w=0 at hw
    subst z; subst w
    simpa [axis,ia.eq_iff] using eqn
  have compactSeg : IsCompact seg := isCompact_Icc.prod isCompact_singleton
  have pointInj (x : Slice) (hx : x∈seg) : ∃ U∈𝓝 x,InjOn f U := by
    rcases x with ⟨t,z⟩
    have hz : z=0:=hx.2
    subst z
    obtain ⟨T,hT⟩:=regular t
    have der : HasFDerivAt f T.toContinuousLinearMap (t,0) :=
      hT.symm ▸ (hf.differentiable (by simp) _).hasFDerivAt
    let d:=hf.contDiffAt.toOpenPartialHomeomorph f der (by simp)
    exact ⟨d.source,d.open_source.mem_nhds (hf.contDiffAt.mem_toOpenPartialHomeomorph_source der (by simp)),d.injOn⟩
  obtain ⟨V,hV,middle,iV⟩:=segInj.exists_isOpen_superset compactSeg (fun _ _=>hf.continuous.continuousAt) pointInj
  obtain ⟨_,W,_,hw,all,zero,strip⟩:=generalized_tube_lemma isCompact_Icc isCompact_singleton hV middle
  obtain ⟨e,he,ball⟩:=Metric.isOpen_iff.mp hw 0 (zero (mem_singleton _))
  let eps:=min 1 e
  have ep : 0<eps:=lt_min zero_lt_one he
  let D := (univ : Set ℝ) ×ˢ Metric.ball (0:ℂ) eps
  have outside {x y : Slice} (hx : R < |x.1|) (hy : y∈D) (same : f x=f y) : x=y := by
    have a₀ : f x=x:=tail x.1 (by linarith) x.2
    by_cases right : 1≤|y.1|
    · exact a₀.symm.trans (same.trans (tail y.1 right y.2))
    have yC : y∈C := ⟨abs_le.mp (le_of_not_ge right),Metric.ball_subset_closedBall ((Metric.ball_subset_ball (min_le_left _ _)) hy.2)⟩
    have bd : |(f y).1|≤B:=hB (mem_image_of_mem _ yC)
    rw [←same,a₀] at bd
    linarith
  have iD : InjOn f D := by
    intro x hx y hy same
    by_cases ax : R < |x.1|
    · exact outside ax hy same
    by_cases ay : R < |y.1|
    · exact (outside ay hx same.symm).symm
    exact iV (strip ⟨all (abs_le.mp (not_lt.mp ax)), ball (Metric.ball_subset_ball (min_le_right _ _) hx.2)⟩)
      (strip ⟨all (abs_le.mp (not_lt.mp ay)), ball (Metric.ball_subset_ball (min_le_right _ _) hy.2)⟩) same
  let Reg := {x : Slice | (fderiv ℝ f x).IsInvertible}
  have openReg : IsOpen Reg := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (hf.continuous_fderiv (by simp))
  let s := Reg ∩ D
  let chart:=localChart f hf s (openReg.inter (isOpen_univ.prod Metric.isOpen_ball)) (iD.mono inter_subset_right) (fun _ h=>h.1)
  refine ⟨⟨chart,fun t=>⟨regular t,mem_univ _,Metric.mem_ball_self ep⟩,axis,2,by norm_num,eps,ep,?_⟩⟩
  intro u hu z hz
  have event : f =ᶠ[𝓝 (u,z)] id := by
    filter_upwards [((continuous_abs.comp continuous_fst).isOpen_preimage _ isOpen_Ioi).mem_nhds
      (show (u,z)∈(fun x:Slice=>|x.1|) ⁻¹' Ioi 1 by change 1 < |u|; linarith)] with x hx
    exact tail x.1 hx.le x.2
  refine ⟨⟨?_,mem_univ _,by simpa [Metric.mem_ball] using hz⟩,tail u (by linarith) z⟩
  change (fderiv ℝ f (u,z)).IsInvertible
  rw [event.fderiv_eq, fderiv_id]
  exact ⟨ContinuousLinearEquiv.refl ℝ Slice,rfl⟩
end EmbeddedSurfaces.Geometry.KnotChoice.LongNeighborhood
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.LongNeighborhood.tubular
