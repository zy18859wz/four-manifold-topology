import IXSurfaceSlitBoundary

/-! The complementary arc in the physical boundary component of an open
rectangular neighborhood gives a path between the two sides of the slit. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
namespace EmbeddedSurfaces.Geometry.SurfaceSlit.Connectivity
open RimIncidence
open private Reflection.wrap from IXSurfaceArcReflection
open private Relative.endTime from VIIIRelativeSurface

open private turn_add from IXSurfaceSlitBoundary

private theorem closed_increasing {f : C(ℝ,Circle)} (L : C(ℝ,ℝ)) (mono : StrictMono L)
    (lift : ∀v,Reflection.wrap (L v)=f v) (inj : Injective f) :
    ∃ p : Path (f (-1)) (f 1), Injective p ∧ range p=(f '' Ioo (-1:ℝ) 1)ᶜ := by
  let a:=L (-1)
  let b:=L 1
  have lt : a<b:=mono (by norm_num)
  have size : b<a+1:=by
    by_contra! bad
    obtain ⟨s,hs⟩:=(isPreconnected_range L.continuous).ordConnected.out
      (mem_range_self (-1:ℝ)) (mem_range_self (1:ℝ)) (show a+1∈Icc a b from ⟨by linarith,bad⟩)
    have same : f s=f (-1):=by rw [←lift,←lift,hs,turn_add]
    obtain rfl : s= -1:=inj same
    change a=a+1 at hs; linarith
  let w (t : I):=(1-t.val)*(a+1)+t.val*b
  have wm (t : I) : b≤w t ∧ w t≤a+1:=by
    unfold w
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr size.le),
      mul_nonneg t.property.1 (sub_nonneg.mpr size.le)]
  have con : Continuous Reflection.wrap:=angleEquiv.continuous.comp (AddCircle.continuous_mk' _)
  let path : Path (f (-1)) (f 1) := {
    toFun t:=Reflection.wrap (w t)
    continuous_toFun:=con.comp (by unfold w; fun_prop)
    source':=by simp [w,turn_add,a,lift]
    target':=by simp [w,b,lift] }
  have winj : Injective w := by
    intro t u eqn; apply Subtype.ext
    have h : (t.val-u.val)*(b-(a+1))=0 := by dsimp [w] at eqn; linarith
    rcases mul_eq_zero.mp h with e|e
    · linarith
    · linarith
  have box (t : I) : w t ∈Ioc a (a+1):=⟨lt.trans_le (wm t).1,(wm t).2⟩
  have pinj : Injective path := fun t u h=>winj ((AddCircle.coe_eq_coe_iff_of_mem_Ioc
    (p:=(1:ℝ)) (box t) (box u)).mp (angleEquiv.injective h))
  refine ⟨path,pinj,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t,rfl⟩ ⟨s,hs,e⟩
    have lo:=mono hs.1; have hi:=mono hs.2
    change f s=Reflection.wrap (w t) at e
    rw [←lift] at e
    have eqn : L s=w t:=(AddCircle.coe_eq_coe_iff_of_mem_Ioc (p:=(1:ℝ))
      (show L s∈Ioc a (a+1) from ⟨lo,hi.le.trans size.le⟩) (box t)).mp (angleEquiv.injective e)
    exact (not_lt_of_ge (wm t).1) (eqn ▸ hi)
  · intro z off
    let q:= AddCircle.equivIoc (1:ℝ) a (angleEquiv.symm z)
    have val : Reflection.wrap q.val=z := by
      unfold Reflection.wrap; rw [show (q.val:AddCircle (1:ℝ))=angleEquiv.symm z from AddCircle.coe_equivIoc]
      exact angleEquiv.apply_symm_apply z
    have above : b≤q.val := by
      by_contra! below
      obtain ⟨s,eqn⟩:=(isPreconnected_range L.continuous).ordConnected.out
        (mem_range_self (-1:ℝ)) (mem_range_self (1:ℝ)) (show q.val∈Icc a b from ⟨q.property.1.le,below.le⟩)
      exact off ⟨s,⟨mono.lt_iff_lt.mp (eqn ▸ q.property.1),mono.lt_iff_lt.mp (eqn ▸ below)⟩,
        (lift s).symm.trans ((congrArg Reflection.wrap eqn).trans val)⟩
    have full:= (isPreconnected_range (f:=w) (by unfold w; fun_prop)).ordConnected
    obtain ⟨t,eqn⟩:=full.out (mem_range_self (1:I)) (mem_range_self (0:I))
      (show q.val∈Icc (w 1) (w 0) by simpa [w] using And.intro above q.property.2)
    exact ⟨t,(congrArg Reflection.wrap eqn).trans val⟩

theorem closed_complementary_arc (f : C(ℝ,Circle)) (inj : Injective f) :
    ∃ p : Path (f (-1)) (f 1), Injective p ∧ range p=(f '' Ioo (-1:ℝ) 1)ᶜ := by
  let c : C(ℝ, AddCircle (1:ℝ)):=(angleEquiv.symm:C(_,_)).comp f
  obtain ⟨a,ha⟩:=QuotientAddGroup.mk_surjective (c 0)
  obtain ⟨L,⟨_,cl⟩,_⟩:=(AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts c 0 a ha
  have lc (t : ℝ) : Reflection.wrap (L t)=f t:=by
    change angleEquiv ((L t:ℝ):AddCircle (1:ℝ))=f t
    rw [show ((L t:ℝ):AddCircle (1:ℝ))=c t from congrFun cl t]; exact angleEquiv.apply_symm_apply _
  rcases L.continuous.strictMono_of_inj (fun x y eqn=>inj ((lc x).symm.trans ((congrArg Reflection.wrap eqn).trans (lc y)))) with up|down
  · exact closed_increasing L up lc inj
  · let n : C(ℝ,ℝ):=⟨Neg.neg,continuous_neg⟩
    obtain ⟨p,pi,im⟩:=closed_increasing (f:=f.comp n) (L.comp n) (fun _ _ h=>down (neg_lt_neg h))
      (fun t=>lc (-t)) (inj.comp neg_injective)
    have images : (f.comp n) '' Ioo (-1:ℝ) 1=f '' Ioo (-1:ℝ) 1:=by
      ext x; constructor
      · rintro ⟨t,⟨l,h⟩,rfl⟩
        exact ⟨-t,⟨by linarith,by linarith⟩,rfl⟩
      · rintro ⟨t,⟨l,h⟩,rfl⟩
        exact ⟨-t,⟨by linarith,by linarith⟩,congrArg f (neg_neg t)⟩
    rw [images] at im
    have shape : ∃ p : Path (f 1) (f (-1)),Injective p ∧ range p=(f '' Ioo (-1:ℝ) 1)ᶜ := by
      simpa [n] using (show ∃p : Path ((f.comp n) (-1)) ((f.comp n) 1),Injective p ∧ range p=(f '' Ioo (-1:ℝ) 1)ᶜ from ⟨p,pi,im⟩)
    obtain ⟨h,i,eqn⟩:=shape
    exact ⟨h.symm,i.comp unitInterval.symmHomeomorph.injective,(Path.symm_range _).trans eqn⟩

end EmbeddedSurfaces.Geometry.SurfaceSlit.Connectivity
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Connectivity.closed_complementary_arc
