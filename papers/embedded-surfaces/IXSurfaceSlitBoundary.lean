import IXSurfaceArcReflection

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

private theorem turn_add (x : ℝ) : Reflection.wrap (x+1)=Reflection.wrap x := by
  unfold Reflection.wrap; congr 1
  simp

private theorem increasing {f : C(ℝ,Circle)} (L : C(ℝ,ℝ)) (mono : StrictMono L)
    (lift : ∀v,Reflection.wrap (L v)=f v) (inj : Injective f) :
    JoinedIn (f '' Ioo (-1:ℝ) 1)ᶜ (f (-1)) (f 1) := by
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
  refine ⟨path,?_⟩
  rintro t ⟨s,hs,e⟩
  have lo:=mono hs.1; have hi:=mono hs.2
  change f s=Reflection.wrap (w t) at e
  rw [←lift] at e
  have eqn : L s=w t:=(AddCircle.coe_eq_coe_iff_of_mem_Ioc (p:=(1:ℝ))
    (show L s∈Ioc a (a+1) from ⟨lo,hi.le.trans size.le⟩)
    (show w t∈Ioc a (a+1) from ⟨lt.trans_le (wm t).1,(wm t).2⟩)).mp (angleEquiv.injective e)
  exact (not_lt_of_ge (wm t).1) (eqn ▸ hi)

theorem complementary_arc (f : C(ℝ,Circle)) (inj : Injective f) :
    JoinedIn (f '' Ioo (-1:ℝ) 1)ᶜ (f (-1)) (f 1) := by
  let c : C(ℝ, AddCircle (1:ℝ)):=(angleEquiv.symm:C(_,_)).comp f
  obtain ⟨a,ha⟩:=QuotientAddGroup.mk_surjective (c 0)
  obtain ⟨L,⟨_,cl⟩,_⟩:=(AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts c 0 a ha
  have lc (t : ℝ) : Reflection.wrap (L t)=f t:=by
    change angleEquiv ((L t:ℝ):AddCircle (1:ℝ))=f t
    rw [show ((L t:ℝ):AddCircle (1:ℝ))=c t from congrFun cl t]; exact angleEquiv.apply_symm_apply _
  rcases L.continuous.strictMono_of_inj (fun x y eqn=>inj ((lc x).symm.trans ((congrArg Reflection.wrap eqn).trans (lc y)))) with up|down
  · exact increasing L up lc inj
  · let n : C(ℝ,ℝ):=⟨Neg.neg,continuous_neg⟩
    have j:=increasing (f:=f.comp n) (L.comp n) (fun _ _ h=>down (neg_lt_neg h))
      (fun t=>lc (-t)) (inj.comp neg_injective)
    have images : (f.comp n) '' Ioo (-1:ℝ) 1=f '' Ioo (-1:ℝ) 1:=by
      ext x; constructor
      · rintro ⟨t,⟨l,h⟩,rfl⟩
        exact ⟨-t,⟨by linarith,by linarith⟩,rfl⟩
      · rintro ⟨t,⟨l,h⟩,rfl⟩
        exact ⟨-t,⟨by linarith,by linarith⟩,congrArg f (neg_neg t)⟩
    rw [images] at j
    simpa [n] using j.symm

variable {X : Type} [TopologicalSpace X] {P : Set X} (J : Ribbon P)
private def traceSide (E : P ≃ₜ Bool×Circle) (b : Bool) (s : ℝ) :=
  E (Relative.trace J b s)
private theorem sameSide (E : P≃ₜBool×Circle) (b : Bool) (s : ℝ) :
    (traceSide J E b s).1=(traceSide J E b 0).1:=
  TotallyDisconnectedSpace.eq_of_continuous _ (continuous_fst.comp (E.continuous.comp (Relative.trace J b).continuous)) s 0

theorem around (E : P≃ₜBool×Circle)
    (distinct : (E (Relative.trace J false 0)).1 ≠ (E (Relative.trace J true 0)).1) :
    JoinedIn J.cut (J.chart (0,-1)) (J.chart (0,1)) := by
  let k:= (traceSide J E false 0).1
  let f : C(ℝ,Circle):=⟨fun s=>(traceSide J E false s).2,continuous_snd.comp (E.continuous.comp (Relative.trace J false).continuous)⟩
  let h : C(Circle,X):=⟨fun z=>(E.symm (k,z)).val,continuous_subtype_val.comp (E.symm.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have eqn (t : ℝ) : h (f t)=J.chart (0,t):=by
    have e : (k,f t)=E (Relative.trace J false t):=Prod.ext (sameSide J E false t).symm rfl
    change (E.symm (k,f t)).val=_
    rw [e,E.symm_apply_apply]; rfl
  have inj : Injective f:=fun x y eq_xy=>congrArg Prod.snd (J.embed.injective ((eqn x).symm.trans ((congrArg h eq_xy).trans (eqn y))))
  obtain ⟨p,hp⟩:=complementary_arc f inj
  refine ⟨(p.map h.continuous).cast (eqn (-1)).symm (eqn 1).symm,?_⟩
  rintro t ⟨⟨u,v⟩,⟨_,hv⟩,bad⟩
  change J.chart (u,v)=(E.symm (k,p t)).val at bad
  have onP := (J.ends u v).mp (bad ▸ (E.symm (k,p t)).property)
  rcases onP with rfl|rfl
  · have e : traceSide J E false v=(k,p t):=(congrArg E (Subtype.ext bad : Relative.trace J false v=E.symm _)).trans (E.apply_symm_apply _)
    exact hp t ⟨v,hv,congrArg Prod.snd e⟩
  · have e : traceSide J E true v=(k,p t):=(congrArg E (Subtype.ext bad : Relative.trace J true v=E.symm _)).trans (E.apply_symm_apply _)
    exact distinct ((congrArg Prod.fst e).symm.trans (sameSide J E true v))

end EmbeddedSurfaces.Geometry.SurfaceSlit.Connectivity
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Connectivity.complementary_arc
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Connectivity.around
