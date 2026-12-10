import VIIIFrameAlgebra
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import VIIILongNeighborhood

/-! Smooth normal coordinates along a given standard-ended smooth long arc.
A lower-dimensional image misses a vector outside every tangent line. -/
noncomputable section
open Set Function Topology Manifold Filter
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace EmbeddedSurfaces.Geometry.KnotChoice.LongFrame
open Rim

private theorem tangent_ends {a : ℝ→Slice} (da : Differentiable ℝ a)
    (ends : ∀ t,1≤|t| → a t=straight t) (t : ℝ) (ht : 1≤|t|) :
    deriv a t=(1,0) := by
  let s : ℝ→Slice:=straight
  have hs : HasDerivAt s (1,0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t (0:ℂ))
  have same (U : Set ℝ) (hu : t∈U) (ud : UniqueDiffWithinAt ℝ U t)
      (agree : EqOn a s U) : deriv a t=(1,0) := by
    rw [←(da t).hasDerivAt.hasDerivWithinAt.derivWithin ud,
      derivWithin_congr agree (agree hu),hs.hasDerivWithinAt.derivWithin ud]
  rcases le_or_gt 0 t with pos|neg
  · exact same (Ici t) self_mem_Ici (uniqueDiffOn_Ici t _ self_mem_Ici)
      (fun u hu=>ends _ ((ht.trans_eq (abs_of_nonneg pos)).trans ((show t≤u from hu).trans (le_abs_self u))))
  · apply same (Iic t) self_mem_Iic (uniqueDiffOn_Iic t _ self_mem_Iic)
    intro u hu
    exact ends _ (by rw [abs_of_neg neg] at ht; linarith [show u≤t from hu,neg_abs_le u])

private def extension (a : ℝ→Slice) (v : Slice) (p : Slice) : Slice :=
  a p.1+normal (deriv a p.1) v p.2
private theorem extension_smooth {a : ℝ→Slice} (h : ContDiff ℝ ∞ a) (v : Slice) :
    ContDiff ℝ ∞ (extension a v) := by
  have hd : ContDiff ℝ ∞ (deriv a) := (contDiff_infty_iff_deriv.mp h).2
  have hr : ContDiff ℝ ∞ Complex.re:=Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im:=Complex.imCLM.contDiff
  have ho : ContDiff ℝ ∞ (Complex.ofReal:ℝ→ℂ):=Complex.ofRealCLM.contDiff
  have mk (x y : ℝ) : Complex.mk x y=(x:ℂ)+(y:ℂ)*Complex.I:= by apply Complex.ext <;> simp
  unfold extension normal cross
  dsimp
  simp_rw [mk,div_eq_mul_inv]
  fun_prop

private theorem regular {a : ℝ→Slice} (h : ContDiff ℝ ∞ a) (v : Slice) (t : ℝ)
    (ht : deriv a t≠0) (away : ∀ z:ℝ,z • deriv a t≠v) (endCoord : v.2≠0) :
    (fderiv ℝ (extension a v) (t,0)).IsInvertible := by
  let H:=fderiv ℝ (extension a v) (t,0)
  have smooth: HasFDerivAt (extension a v) H (t,0):=((extension_smooth h v).differentiable (by simp) _).hasFDerivAt
  have ax : (fun x : ℝ=>extension a v (x,0))=a:=funext fun z=>by simp [extension]
  have deriv₁ :=smooth.comp t (hasFDerivAt_prodMk_left t (0:ℂ) (𝕜:=ℝ))
  change HasFDerivAt (fun x:ℝ=>extension a v (x,0)) _ t at deriv₁
  rw [ax] at deriv₁
  have D (r : ℝ) : H (r,0)=r • deriv a t := by
    have he:=DFunLike.congr_fun deriv₁.fderiv r
    exact he.symm.trans (fderiv_eq_smul_deriv r)
  let N : ℂ →L[ℝ] Slice := (normal (deriv a t) v).toContinuousLinearMap
  have deriv₂:=smooth.comp (0:ℂ) (hasFDerivAt_prodMk_right t (0:ℂ) (𝕜:=ℝ))
  change HasFDerivAt (fun z : ℂ=> a t + N z) _ 0 at deriv₂
  have literal : HasFDerivAt (fun z : ℂ=> a t + N z) N 0:=(hasFDerivAt_const_add_iff (a t)).mpr N.hasFDerivAt
  have HV (z : ℂ) : H (0,z)=N z:=DFunLike.congr_fun (deriv₂.unique literal) z
  have inj : Injective H := by
    apply (injective_iff_map_eq_zero H).mpr
    rintro ⟨r,z⟩ eqn
    have decomp : (r,z)=(r,0)+(0,z):=by simp
    rw [decomp,map_add,D,HV] at eqn
    obtain ⟨r0,z0⟩:=transverse ht away endCoord eqn
    exact Prod.ext r0 z0
  let e:=ContinuousLinearEquiv.ofBijective H (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj))
  exact ⟨e,ContinuousLinearEquiv.coe_ofBijective H _ _⟩

theorem exists_extension {a : ℝ→Slice} (emb : IsSmoothEmbedding 𝓘(ℝ,ℝ) sliceModel ∞ a)
    (straight : ∀ t,1≤|t| → a t=Rim.straight t) :
    ∃ f : Slice→Slice, ContDiff ℝ ∞ f ∧ (∀ t,f (t,0)=a t) ∧
      (∀ t,(fderiv ℝ f (t,0)).IsInvertible) ∧ ∀ t,1≤|t| → ∀ z:ℂ,f (t,z)=(t,z) := by
  have smooth:ContDiff ℝ ∞ a:=emb.contMDiff.contDiff
  obtain ⟨da,hT⟩:=contDiff_infty_iff_deriv.mp smooth
  let cone (p : ℝ×ℝ):=p.2 • deriv a p.1
  have diff : Differentiable ℝ cone := by unfold cone; have dt := hT.differentiable (by simp); fun_prop
  have dim : Module.finrank ℝ (ℝ×ℝ)<Module.finrank ℝ Slice:=by simp [Module.finrank_prod,Complex.finrank_real_complex]
  obtain ⟨v,out⟩:=(diff.dense_compl_range_of_finrank_lt_finrank dim).nonempty
  have away (t r : ℝ) : r • deriv a t≠v:=fun e=>out ⟨(t,r),e⟩
  have nz (t : ℝ) : deriv a t≠0:=by
    have inj:=emb.isImmersion.mfderiv_injective (by simp) t
    rw [mfderiv_eq_fderiv] at inj
    intro z
    have ii : Injective (fderiv ℝ a t):=inj
    have ev : fderiv ℝ a t (1:ℝ)=fderiv ℝ a t (0:ℝ):=by rw [map_zero]; exact z
    exact (one_ne_zero : (1:ℝ)≠0) (ii ev)
  have endCoord : v.2≠0:=by
    intro zero
    apply away 1 v.1
    rw [tangent_ends da straight 1 (by norm_num)]
    exact Prod.ext (by simp) (by simp [zero])
  refine ⟨extension a v,extension_smooth smooth v,fun t=>by simp [extension],
    fun t=>regular smooth v t (nz t) (away t) endCoord,?_⟩
  intro t ht z
  rw [extension,straight t ht,tangent_ends da straight t ht,normal_end v endCoord]
  exact Prod.ext (add_zero _) (zero_add _)

theorem relativeTubular : KnotClosure.RelativeTubular := by
  intro a emb ends
  obtain ⟨f,smooth,ax,reg,tail⟩:=exists_extension emb ends
  exact LongNeighborhood.tubular emb.isEmbedding.injective f smooth ax reg tail
end EmbeddedSurfaces.Geometry.KnotChoice.LongFrame
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.LongFrame.exists_extension
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.LongFrame.relativeTubular
