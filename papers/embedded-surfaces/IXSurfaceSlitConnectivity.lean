import IXSurfaceSlitBoundary

/-! A spanning arc between the two different boundary circles does not
separate the compact surface. The slit is a retract of the whole surface. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace EmbeddedSurfaces.Geometry.SurfaceSlit.Connectivity
open private Ribbon.Width Ribbon.edge Ribbon.at_side Ribbon.side Ribbon.band Ribbon.outside
  Ribbon.band_inj Ribbon.cover Ribbon.bank_or_edge from VIIISpanningCut

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {P : Set X} (J : Ribbon P)

private def longSide (b : Bool) : Path (Ribbon.edge J b 0) (Ribbon.edge J b 1) where
  toFun t:= Ribbon.edge J b t
  continuous_toFun := (J.chart.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  source' := rfl
  target' := rfl

/-- The connecting path between the two banks at one end suffices. It
provides the missing middle part of a continuous folding of the rectangle
onto the complementary surface, with the two long sides fixed pointwise. -/
theorem retract_of_route (route : JoinedIn J.cut (J.chart (0,-1)) (J.chart (0,1))) :
    ∃ R : C(X,J.cut),∀ p : J.cut,R p.val=p := by
  obtain ⟨p,along⟩:=route
  let a:=longSide J false
  let b:=longSide J true
  let mid : Path (a 0) (b 0):={
    toFun t:=⟨p t,along t⟩
    continuous_toFun:=p.continuous.subtype_mk _
    source':=Subtype.ext p.source
    target':=Subtype.ext p.target }
  let tail (s : ℝ) := if s≤1 then mid.extend s else b.extend (s-1)
  have ct : Continuous tail := mid.continuous_extend.if_le (b.continuous_extend.comp (continuous_id.sub continuous_const))
    continuous_id continuous_const (by rintro _ rfl; simp [mid.extend_one])
  let paths (s : ℝ):=if s≤0 then a.extend (-s) else tail s
  have cp : Continuous paths := (a.continuous_extend.comp continuous_neg).if_le ct continuous_id continuous_const
    (by rintro _ rfl; simp [tail])
  have atLeft (t : I) : paths (-t.val)=a t := by
    simp only [paths,ite_eq_left (neg_nonpos.mpr t.property.1),neg_neg,Path.extend_apply _ t.property]
  have atRight (t : I) : paths (1+t.val)=b t := by
    have ht:=t.property.1
    rcases eq_or_lt_of_le ht with h|h
    · have zz : t=0:=Subtype.ext h.symm
      subst t
      simp [paths,tail,mid]
    · rw [show paths (1+t.val)=b.extend (1+t.val-1) by
            simp [paths,tail,show ¬ 1+t.val≤0 by linarith, show ¬ 1+t.val≤1 by linarith],
          show 1+t.val-1=t.val by ring,Path.extend_apply _ t.property]
  let w (s : Ribbon.Width):=(s.val+1)/2
  let band : C(I×Ribbon.Width,J.cut):=⟨fun q=>paths ((1-w q.2)*(-q.1.val)+w q.2*(1+q.1.val)),cp.comp (by unfold w; fun_prop)⟩
  have matchSide (v : I×Ribbon.Width) (k : Bool) (hs : v.2.val=Ribbon.side k) : band v=Ribbon.edge J k v.1 := by
    change paths ((1-(v.2.val+1)/2)*(-v.1.val)+(v.2.val+1)/2*(1+v.1.val))=_
    cases k
    · change v.2.val= -1 at hs
      rw [hs,show (1-((-1:ℝ)+1)/2)*(-v.1.val)+((-1:ℝ)+1)/2*(1+v.1.val) = -v.1.val by ring]; exact atLeft v.1
    · change v.2.val=1 at hs
      rw [hs,show (1-((1:ℝ)+1)/2)*(-v.1.val)+((1:ℝ)+1)/2*(1+v.1.val) = 1+v.1.val by ring]; exact atRight v.1
  let F : C(J.cut ⊕ (I×Ribbon.Width),X):=⟨Sum.elim (Ribbon.outside J) (Ribbon.band J),
    (Ribbon.outside J).continuous.sumElim (Ribbon.band J).continuous⟩
  let B : C(J.cut ⊕ (I×Ribbon.Width),J.cut):=⟨Sum.elim id band,continuous_id.sumElim band.continuous⟩
  have sur : Surjective F := by
    intro x; rcases (Ribbon.cover J x) with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact ⟨.inl v,rfl⟩
    · exact ⟨.inr v,rfl⟩
  have cross (x : J.cut) (v : I×Ribbon.Width) (eqn : x.val=Ribbon.band J v) : x=band v := by
    obtain ⟨k,hs,hx⟩:=Ribbon.bank_or_edge J x v eqn
    exact hx.trans (matchSide v k hs).symm
  have fib : ∀ {x y},F x=F y → B x=B y := by
    rintro (x|x) (y|y) eqn
    · exact Subtype.ext eqn
    · exact cross x y eqn
    · exact (cross y x eqn.symm).symm
    · exact congrArg band (Ribbon.band_inj J eqn)
  let q:=IsQuotientMap.of_surjective_continuous sur F.continuous
  exact ⟨q.lift B (fun {x y} e=>fib e),fun x=>DFunLike.congr_fun (q.lift_comp B (fun {x y} e=>fib e)) (.inl x)⟩

theorem cut_connected [PathConnectedSpace X] (E : P≃ₜBool×Circle)
    (distinct : (E (Relative.trace J false 0)).1 ≠ (E (Relative.trace J true 0)).1) :
    PathConnectedSpace J.cut := by
  obtain ⟨R,fixed⟩:=retract_of_route J (around J E distinct)
  exact (show Surjective R from fun x=>⟨x.val,fixed x⟩).pathConnectedSpace R.continuous

private def axis (J : Ribbon P) : Set X:=range (fun t : I=>J.chart (t,0))

/-- Connectivity also holds for the complement of the unthickened physical
arc. A point of the open ribbon outside the core is joined to the slit by
moving monotonically away from the center. -/
theorem arc_nonseparating [PathConnectedSpace X] (E : P≃ₜBool×Circle)
    (distinct : (E (Relative.trace J false 0)).1 ≠ (E (Relative.trace J true 0)).1) :
    IsPathConnected (range (fun t : I=>J.chart (t,0)))ᶜ := by
  have pc:=isPathConnected_iff_pathConnectedSpace.mpr (cut_connected J E distinct)
  have sub : J.cut⊆(axis J)ᶜ:=by
    rintro _ h ⟨t,rfl⟩
    exact h ⟨(t,0),⟨mem_univ _,by norm_num⟩,rfl⟩
  obtain ⟨x,hx,paths⟩:=pc
  refine ⟨x,sub hx,?_⟩
  intro y off
  by_cases inside : y∈J.cut
  · exact (paths inside).mono sub
  · have hit : y∈J.chart '' (univ ×ˢ Ioo (-1:ℝ) 1):=Classical.not_not.mp inside
    obtain ⟨⟨t,v⟩,hv,rfl⟩:=hit
    have ne : v≠0:=by rintro rfl; exact off ⟨t,rfl⟩
    let b:=decide (0<v)
    let s:=Ribbon.side b
    let f : C(ℝ,X):=⟨fun a=>J.chart (t,a), J.chart.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let step:=Path.segment s v
    refine ((paths (Ribbon.at_side J b t)).mono sub).trans ⟨step.map f.continuous,?_⟩
    rintro u ⟨q,eqn⟩
    have eqv : (0:ℝ)=step u := congrArg Prod.snd (J.embed.injective eqn)
    have hm := (Path.range_segment s v) ▸ (mem_range_self (f:=step) u)
    rw [segment_eq_uIcc] at hm
    rcases lt_or_gt_of_ne ne with neg|pos
    · have ss : s= -1:=by simp [s,Ribbon.side,b,not_lt.mpr neg.le]
      rw [←eqv,ss,Set.mem_uIcc] at hm; rcases hm with a|a <;> linarith [a.1,a.2]
    · have ss : s=1:=by simp [s,Ribbon.side,b,pos]
      rw [←eqv,ss,Set.mem_uIcc] at hm; rcases hm with a|a <;> linarith [a.1,a.2]

end EmbeddedSurfaces.Geometry.SurfaceSlit.Connectivity
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Connectivity.retract_of_route
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Connectivity.cut_connected
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Connectivity.arc_nonseparating
