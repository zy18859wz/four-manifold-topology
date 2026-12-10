import IXSurfaceSlitCircle

/-! Relative matching with independently chosen transverse endpoint
coordinates. The resulting homeomorphism matches the entire bands and
the old perimeter components as sets. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000
namespace EmbeddedSurfaces.Geometry.SurfaceSlit.Matching
open private Relative.endTime from VIIIRelativeSurface
open private Connectivity.color Connectivity.rest Connectivity.different Connectivity.leftover from IXSurfaceSlitCircle
open private Connectivity.sameSide from IXSurfaceSlitBoundary
open private Ribbon.side Ribbon.edge Ribbon.banks Ribbon.banks_inj Ribbon.band Ribbon.band_inj Ribbon.cover
  Ribbon.bank_or_edge Ribbon.outside Ribbon.Width paste from VIIISpanningCut
variable {X : Type} [TopologicalSpace X] [T2Space X] {P:Set X} (J : Ribbon P) (E : P≃ₜBool×Circle)

def component (c : Bool) : Set X := {x | ∃p:P,p.val=x ∧ (E p).1=c}
def label (b : Bool) : Bool := (E (Relative.trace J b 0)).1
abbrev Distinct := label J E false≠label J E true

private structure Ends where
  p : ∀ b,Path (J.chart (Relative.endTime b,-1)) (J.chart (Relative.endTime b,1))
  emb : ∀ b,Injective (p b)
  image : ∀ b,range (p b)=Connectivity.rest J E b

private def ends (d : Distinct J E) : Ends J E := by
  choose p e h using Connectivity.leftover J E d;exact ⟨p,e,h⟩

omit [T2Space X] in
private theorem in_rest (a : Ends J E) (b : Bool) (t : I) : a.p b t∈Connectivity.rest J E b :=
   a.image b ▸ mem_range_self t
private def cap (a : Ends J E) : C(Bool×I,J.boundary) :=
  ⟨fun q=>⟨⟨a.p q.1 q.2,(in_rest J E a q.1 q.2).1⟩,Or.inl (by
      obtain ⟨z,h,_⟩:=(in_rest J E a q.1 q.2).2;change a.p q.1 q.2 ∈ P; rw [←h];exact z.property)⟩,
    (continuous_prod_of_discrete_left.mpr fun b=>(a.p b).continuous).subtype_mk _ |>.subtype_mk _⟩

private theorem cap_inj (d : Distinct J E) (a : Ends J E) : Injective (cap J E a) := by
  rintro ⟨b,s⟩ ⟨c,t⟩ e
  have eqn:a.p b s=a.p c t:=congrArg (fun x:J.boundary=>x.val.val) e
  obtain ⟨z,zx,hz⟩:=(in_rest J E a b s).2
  obtain ⟨w,wx,hw⟩:=(in_rest J E a c t).2
  obtain rfl:b=c:=Connectivity.different J E d (hz.symm.trans ((congrArg (fun v:P=>(E v).1) (Subtype.ext (zx.trans (eqn.trans wx.symm)) : z=w)).trans hw))
  exact Prod.ext rfl (a.emb b eqn)

private theorem incidence (d : Distinct J E) (a : Ends J E) (v w : Bool×I) :
    cap J E a v = Ribbon.banks J w ↔ v.2=Relative.endTime w.1 ∧ w.2=Relative.endTime v.1 := by
  obtain ⟨b,t⟩:=v; obtain ⟨k,u⟩:=w; constructor
  · intro e
    have eqn : a.p b t=J.chart (u,Ribbon.side k):=congrArg (fun x:J.boundary=>x.val.val) e
    obtain ⟨z,zx,hz⟩:=(in_rest J E a b t).2
    have mark : z.val=J.chart (u,Ribbon.side k):=zx.trans eqn
    have atEnd := (J.ends ..).mp (mark ▸ z.property)
    obtain ⟨c,hc⟩ : ∃c,u=Relative.endTime c:=by rcases atEnd with rfl|rfl; exact ⟨false,rfl⟩;exact ⟨true,rfl⟩
    subst u
    have ev:z=Relative.trace J c (Ribbon.side k):=Subtype.ext mark
    obtain rfl:b=c:=Connectivity.different J E d (hz.symm.trans ((congrArg (fun v:P=>(E v).1) ev).trans (Connectivity.sameSide ..)))
    refine ⟨a.emb b ?_,rfl⟩; cases k
    · exact eqn.trans (a.p b).source.symm
    · exact eqn.trans (a.p b).target.symm
  · rintro ⟨ht,hu⟩;change t=Relative.endTime k at ht;change u=Relative.endTime b at hu;subst t;subst u
    apply Subtype.ext;apply Subtype.ext
    cases k; exact (a.p b).source; exact (a.p b).target

private theorem full (d : Distinct J E) (a : Ends J E) (x : J.boundary) :
    x∈range (cap J E a) ∨ x∈range (Ribbon.banks J) := by
  rcases x.property with h|⟨b,t,e⟩
  · let z : P:=⟨_,h⟩
    have two (a b c : Bool) : a≠b → c=a ∨ c=b:=by decide +revert
    obtain ⟨k,hk⟩ : ∃k,(E z).1=Connectivity.color J E k:=by
      rcases two _ _ (E z).1 d with h|h;exact ⟨false,h⟩;exact ⟨true,h⟩
    have mem : x.val.val∈range (a.p k):=(a.image k).symm ▸ (show x.val.val∈Connectivity.rest J E k from ⟨x.val.property,z,rfl,hk⟩)
    obtain ⟨t,ht⟩:=mem; exact Or.inl ⟨(k,t),Subtype.ext (Subtype.ext ht)⟩
  · exact Or.inr ⟨(b,t),Subtype.ext e⟩

variable (K : Ribbon P)
private theorem match_ends (dj : Distinct J E) (dk : Distinct K E) (a : Ends J E) (b : Ends K E):
    ∃ H : J.boundary≃ₜK.boundary,(∀p,H (cap J E a p)=cap K E b p) ∧
      ∀p,H (Ribbon.banks J p)=Ribbon.banks K p :=
  paste (cap J E a) (Ribbon.banks J) (cap K E b) (Ribbon.banks K)
    (cap_inj J E dj a) (Ribbon.banks_inj J) (cap_inj K E dk b) (Ribbon.banks_inj K)
    (full J E dj a) (full K E dk b)
    (fun v w=>(incidence J E dj a v w).trans (incidence K E dk b v w).symm)

private def part (b:Bool) : Ribbon.Width→X:=fun s=>J.chart (Relative.endTime b,s.val)
private theorem splits (d : Distinct J E) (a : Ends J E) (b : Bool) :
    component E (label J E b)=range (a.p b) ∪ range (part J b) := by
  ext x; constructor
  · rintro ⟨z,zx,hz⟩
    by_cases cut:x∈J.cut
    · exact Or.inl ((a.image b).symm ▸ (show x∈Connectivity.rest J E b from ⟨cut,z,zx,hz⟩))
    · obtain ⟨⟨t,s⟩,⟨_,lo,hi⟩,eqn⟩:=show x∈J.chart '' (univ×ˢIoo (-1:ℝ) 1) from Classical.not_not.mp cut
      have ep:=(J.ends t s).mp ((eqn.trans zx.symm) ▸ z.property)
      obtain ⟨k,rfl⟩ : ∃k,t=Relative.endTime k:=by rcases ep with rfl|rfl;exact ⟨false,rfl⟩;exact ⟨true,rfl⟩
      have e : Relative.trace J k s=z:=Subtype.ext (eqn.trans zx.symm)
      obtain rfl:k=b:= Connectivity.different J E d ((Connectivity.sameSide J E k s).symm.trans ((congrArg (fun p:P=>(E p).1) e).trans hz))
      exact Or.inr ⟨⟨s,lo.le,hi.le⟩,eqn⟩
  · rintro (⟨t,rfl⟩|⟨s,rfl⟩)
    · exact (in_rest J E a b t).2
    · exact ⟨Relative.trace J b s.val,rfl,Connectivity.sameSide ..⟩

/-- An extension theorem only on the slit yields a homeomorphism of the
original surface taking both physical coordinates of the deleted band
to their counterparts. The two old perimeter components are matched. -/
theorem bands [CompactSpace X] (dj : Distinct J E) (dk : Distinct K E)
    (extend : ∀ h:J.boundary≃ₜK.boundary,∃ e:J.cut≃ₜK.cut,∀x:J.boundary,e x.val=(h x).val) :
    ∃ F : X≃ₜX, (∀ (t:I) (s:ℝ),s∈Icc (-1:ℝ) 1 → F (J.chart (t,s))=K.chart (t,s)) ∧
      ∀b,F '' component E (label J E b)=component E (label K E b) := by
  let a:=ends J E dj;let b:=ends K E dk
  obtain ⟨H,capH,sideH⟩:=match_ends J E K dj dk a b
  obtain ⟨e,ext⟩:=extend H
  let L:=(Ribbon.outside K).comp (e:C(J.cut,K.cut))
  have cov (x:X) : x∈range L ∨ x∈range (Ribbon.band K):=by
    rcases Ribbon.cover K x with ⟨v,rfl⟩|h
    · exact Or.inl ⟨e.symm v,congrArg (Ribbon.outside K) (e.apply_symm_apply v)⟩
    · exact Or.inr h
  have rails (c:Bool) (t:I) : e (Ribbon.edge J c t)=Ribbon.edge K c t :=
    (ext (Ribbon.banks J (c,t))).trans (congrArg Subtype.val (sideH (c,t)))
  have cross (x:J.cut) (v:I×Ribbon.Width) : Ribbon.outside J x=Ribbon.band J v ↔ L x=Ribbon.band K v:=by
    constructor
    · intro eqn;obtain ⟨k,y,h⟩:=Ribbon.bank_or_edge J x v eqn
      change (e x).val=K.chart (v.1,v.2.val);rw [h,rails,y];rfl
    · intro eqn;obtain ⟨k,y,h⟩:=Ribbon.bank_or_edge K (e x) v eqn
      have same:x=Ribbon.edge J k v.1:=e.injective (h.trans (rails k v.1).symm)
      change x.val=J.chart (v.1,v.2.val);rw [same,y];rfl
  obtain ⟨F,old,band⟩:=paste (Ribbon.outside J) (Ribbon.band J) L (Ribbon.band K)
    Subtype.val_injective (Ribbon.band_inj J) (Subtype.val_injective.comp e.injective) (Ribbon.band_inj K)
    (Ribbon.cover J) cov cross
  refine ⟨F,fun t s hs=>band (t,⟨s,hs⟩),?_⟩
  intro c
  have oldcap (t:I) : F (a.p c t)=b.p c t:=
    (old (cap J E a (c,t)).val).trans (congrArg Subtype.val ((ext (cap J E a (c,t))).trans (congrArg Subtype.val (capH (c,t)))))
  have oldpart (t:Ribbon.Width) : F (part J c t)=part K c t:=band (Relative.endTime c,t)
  rw [splits J E dj a,splits K E dk b,image_union,←range_comp,←range_comp]
  exact congrArg₂ (· ∪ ·) (congrArg range (funext oldcap)) (congrArg range (funext oldpart))

end EmbeddedSurfaces.Geometry.SurfaceSlit.Matching
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Matching.bands
