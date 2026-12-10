import IXBoundaryTraversal
import VIIIRelativeSurface

/-! A positive circle homeomorphism fixing the center preserves the local
order in the real parameter of every injective arc through that center. -/
noncomputable section
open Set Function Topology ContinuousMap Filter
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.PhaseIX.RibbonOrder
open RimIncidence Labels.MarkedCircle SurfaceBanks SurfaceSlit.Relative Rim.History.ArcMarked
open private BoundaryTraversal.wrap BoundaryTraversal.wrap_zero BoundaryTraversal.centered BoundaryTraversal.centered_degree
  BoundaryTraversal.centered_one BoundaryTraversal.lift_data from IXBoundaryTraversal

theorem increasing {f : C(ℝ,Circle)} (inj : Injective f) (h : Circle≃ₜCircle)
    (pos : signedDegree (h:C(_,_))=.ofAdd 1) (fixed : h (f 0)=f 0)
    (T : OpenPartialHomeomorph ℝ ℝ) (zero : 0∈T.source) (value : T 0=0)
    (germ : ∀ᶠ t in 𝓝 (0:ℝ), h (f (T t))=f t) :
    ∃ U ∈ 𝓝 (0:ℝ), StrictMonoOn T U := by
  let p:=f 0
  let F : C(ℝ,C₁) := ⟨fun t=>angleEquiv.symm (p⁻¹*f t),by fun_prop⟩
  have z : F 0=0 := by
    change angleEquiv.symm ((f 0)⁻¹*f 0)=0
    rw [inv_mul_cancel]
    exact angleEquiv.symm_apply_eq.mpr (by simpa [BoundaryTraversal.wrap] using BoundaryTraversal.wrap_zero.symm)
  obtain ⟨A,⟨base,over⟩,_⟩:=(AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts F 0 0 (by simpa using z.symm)
  have fa (t : ℝ) : BoundaryTraversal.wrap (A t)=p⁻¹*f t := by
    change angleEquiv ((A t:ℝ):C₁)=_
    rw [show ((A t:ℝ):C₁)=F t from congrFun over t];exact angleEquiv.apply_symm_apply _
  have ai : Injective A:=fun s t eqn=>inj (mul_left_cancel ((fa s).symm.trans ((congrArg BoundaryTraversal.wrap eqn).trans (fa t))))
  obtain ⟨b,L,inc,zL,_,d,lift⟩:=BoundaryTraversal.lift_data (BoundaryTraversal.centered h p) (BoundaryTraversal.centered_one h p)
  rw [BoundaryTraversal.centered_degree,pos] at d
  cases b with
  | true =>
    have bad:=congrArg Multiplicative.toAdd d
    change (1:ℤ)= -1 at bad;omega
  | false =>
    have ct : ContinuousAt T (0:ℝ):= T.continuousAt zero
    let W : Set ℝ:=Ioo (-(1/2:ℝ)) (-(1/2:ℝ)+1)
    have openW : IsOpen W:=isOpen_Ioo
    have mem : (0:ℝ)∈W:=by constructor <;> norm_num
    have aw : ∀ᶠ t in 𝓝 (0:ℝ), A t∈W:= A.continuous.continuousAt (openW.mem_nhds (by rw [base];exact mem))
    have lw : ∀ᶠ t in 𝓝 (0:ℝ), L (A (T t))∈W:=
      (L.continuous.continuousAt.comp (A.continuous.continuousAt.comp ct)) (openW.mem_nhds (by change L (A (T 0))∈W; rw [value,base,zL];exact mem))
    have eqs : ∀ᶠ t in 𝓝 (0:ℝ), L (A (T t))=A t := by
      filter_upwards [germ,aw,lw] with t e sm big
      apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self big) (Ioo_subset_Ico_self sm)).mp
      apply angleEquiv.injective
      change BoundaryTraversal.wrap (L (A (T t)))=BoundaryTraversal.wrap (A t)
      have c:=congrArg angleEquiv (lift (A (T t)))
      change _ = angleEquiv (angleEquiv.symm _) at c
      rw [angleEquiv.apply_symm_apply] at c
      change BoundaryTraversal.wrap (L (A (T t)))=_ at c
      rw [c,fa t]
      change (h p)⁻¹ * h (p * BoundaryTraversal.wrap (A (T t)))=p⁻¹*f t
      rw [fa, mul_inv_cancel_left, fixed,e]
    refine ⟨_,eqs,?_⟩
    intro s hs t ht ord
    change L (A (T s))=A s at hs
    change L (A (T t))=A t at ht
    rcases A.continuous.strictMono_of_inj ai with asc|desc
    · exact asc.lt_iff_lt.mp (inc.lt_iff_lt.mp (hs.symm ▸ ht.symm ▸ asc ord))
    · apply desc.lt_iff_gt.mp
      apply inc.lt_iff_lt.mp
      rw [hs,ht]
      exact desc ord

end EmbeddedSurfaces.Geometry.PhaseIX.RibbonOrder
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.RibbonOrder.increasing
