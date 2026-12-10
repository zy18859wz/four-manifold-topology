import VIIIRelativeSurface
import Batteries.Tactic.OpenPrivate

/-! Reglue a compact rectangular strip after interchanging its two long sides. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
namespace EmbeddedSurfaces.Geometry.SurfaceSlit.Reflection
open private paste Ribbon.side Ribbon.edge Ribbon.banks Ribbon.old Ribbon.at_side
  Ribbon.outside Ribbon.band Ribbon.cover Ribbon.bank_or_edge Ribbon.Width
  Ribbon.banks_inj Ribbon.boundary_cover Ribbon.band_inj Ribbon.chart_mem from VIIISpanningCut
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {P : Set X}
variable (J : Ribbon P)

private def endpoint (t : I) (ht : t=0 ∨ t=1) (s : ℝ) : P := ⟨J.chart (t,s),(J.ends t s).mpr ht⟩
private def corner (b : Bool) : Ribbon.Width := ⟨Ribbon.side b,by cases b <;> norm_num [Ribbon.side]⟩

/-- A reflection of the old perimeter and a rectangular change of coordinates
with matching end maps give an actual self-homeomorphism after extension
over the slit. -/
theorem reglue (closedP : IsClosed P) (R : P ≃ₜ P) (F : I×Ribbon.Width ≃ₜ I×Ribbon.Width)
    (height : ∀ u,(F u).1=u.1)
    (sides : ∀ t b,F (t,corner b)=(t,corner (!b)))
    (ends : ∀ t (ht : t=0 ∨ t=1) (s : Ribbon.Width),
      (R (endpoint J t ht s.val)).val=(Ribbon.band J) (F (t,s)))
    (extend : ∀ h : J.boundary ≃ₜ J.boundary,
      ∃ E : J.cut ≃ₜ J.cut,∀ z : J.boundary,E z.val=(h z).val) :
    ∃ H : X≃ₜX,∀ z : P,H z.val=(R z).val := by
  let : CompactSpace J.rem:= isCompact_iff_compactSpace.mp (closedP.inter J.closed).isCompact
  have swap : ∀ (b : Bool) (t : I),(Ribbon.band J) (F (t,corner b))=J.chart (t,Ribbon.side (!b)) := by
    intro b t; rw [sides]; rfl
  have faces (t : I) (s : Ribbon.Width) : (F (t,s)).2.val∈Ioo (-1:ℝ) 1 ↔ s.val∈Ioo (-1:ℝ) 1 := by
    have border (v : Ribbon.Width) : v.val∉Ioo (-1:ℝ) 1 ↔ ∃b,v=corner b := by
      constructor
      · intro out
        by_cases eqn : v.val= -1
        · exact ⟨false,Subtype.ext eqn⟩
        · exact ⟨true,Subtype.ext (le_antisymm v.property.2 (le_of_not_gt (fun lt=>out ⟨lt_of_le_of_ne v.property.1 (Ne.symm eqn),lt⟩)))⟩
      · rintro ⟨b,rfl⟩; cases b <;> norm_num [corner,Ribbon.side]
    apply not_iff_not.mp
    rw [border,border]
    constructor
    · rintro ⟨b,h⟩
      refine ⟨!b,congrArg Prod.snd (F.injective (show F (t,s)=F (t,corner (!b)) from ?_))⟩
      rw [sides,Bool.not_not]; exact Prod.ext (height _) h
    · rintro ⟨b,rfl⟩; exact ⟨!b,congrArg Prod.snd (sides t b)⟩
  have rem (z : P) : z.val∈J.cut ↔ (R z).val∈J.cut := by
    apply not_congr
    constructor
    · rintro ⟨⟨t,s⟩,⟨_,hs⟩,eqn⟩
      have ht: t=0 ∨ t=1:=(J.ends t s).mp (eqn ▸ z.property)
      let w : Ribbon.Width:=⟨s,hs.1.le,hs.2.le⟩
      have ez : endpoint J t ht s=z:=Subtype.ext eqn
      exact ⟨((F (t,w)).1,(F (t,w)).2.val),⟨mem_univ _,(faces t w).mpr hs⟩,
        (ends t ht w).symm.trans (congrArg (fun p : P=>(R p).val) ez)⟩
    · rintro ⟨⟨t,s⟩,⟨_,hs⟩,ez⟩
      let w : Ribbon.Width:=⟨s,hs.1.le,hs.2.le⟩
      obtain ⟨⟨u,v⟩,eqn⟩:=F.surjective (t,w)
      have ut : u=t := (height (u,v)).symm.trans (congrArg Prod.fst eqn)
      subst u
      have ht : t=0 ∨ t=1 := (J.ends t s).mp (ez ▸ (R z).property)
      have pre : R (endpoint J t ht v.val)=R z := by apply Subtype.ext; rw [ends t ht v,eqn]; exact ez
      refine ⟨(t,v.val),⟨mem_univ _,(faces t v).mp ?_⟩,congrArg Subtype.val (R.injective pre)⟩
      rw [eqn]; exact hs
  let rev : J.rem≃ₜ J.rem := {
    toFun p:=⟨(R (⟨p.val,p.property.1⟩:P)).val,(R ⟨p.val,p.property.1⟩).property,(rem _).mp p.property.2⟩
    invFun p:=⟨(R.symm (⟨p.val,p.property.1⟩:P)).val,(R.symm ⟨p.val,p.property.1⟩).property,(rem _).mpr (by simpa using p.property.2)⟩
    left_inv p:=Subtype.ext (congrArg (fun s : P => s.val) (R.symm_apply_apply (⟨p.val,p.property.1⟩:P)))
    right_inv p:=Subtype.ext (congrArg (fun s : P => s.val) (R.apply_symm_apply (⟨p.val,p.property.1⟩:P)))
    continuous_toFun:=by fun_prop
    continuous_invFun:=by fun_prop }
  let revBool : Bool≃ₜBool := ⟨⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩,continuous_of_discreteTopology,continuous_of_discreteTopology⟩
  let flip : Bool×I ≃ₜ Bool×I := revBool.prodCongr (.refl I)
  let A:= (Ribbon.old J).comp (⟨rev,rev.continuous⟩ : C(J.rem,J.rem))
  let B:= (Ribbon.banks J).comp (⟨flip,flip.continuous⟩ : C(Bool×I,Bool×I))
  have cov (p : J.boundary) : p∈range A ∨ p∈range B := by
    rcases (Ribbon.boundary_cover J) p with ⟨a,rfl⟩|⟨a,rfl⟩
    · exact Or.inl ⟨rev.symm a,congrArg (Ribbon.old J) (rev.apply_symm_apply a)⟩
    · exact Or.inr ⟨flip.symm a,congrArg (Ribbon.banks J) (flip.apply_symm_apply a)⟩
  have cross (x : J.rem) (v : Bool×I) : (Ribbon.old J) x=(Ribbon.banks J) v ↔ A x=B v := by
    have hl (ht : v.2=0 ∨ v.2=1) := (ends v.2 ht (corner v.1)).trans (swap v.1 v.2)
    constructor
    · intro eqn
      have val : x.val=J.chart (v.2,Ribbon.side v.1):=congrArg (fun k : J.boundary=>k.val.val) eqn
      have ht: v.2=0 ∨ v.2=1:=(J.ends ..).mp (val ▸ x.property.1)
      apply Subtype.ext; apply Subtype.ext
      exact (congrArg (fun k : P=>(R k).val) (Subtype.ext val : ⟨x.val,x.property.1⟩=endpoint J _ ht _)).trans (hl ht)
    · intro eqn
      have val : (R ⟨x.val,x.property.1⟩).val=J.chart (v.2,Ribbon.side (!v.1)):=congrArg (fun k : J.boundary=>k.val.val) eqn
      have ht : v.2=0 ∨ v.2=1:=(J.ends ..).mp (val ▸ (R ⟨x.val,x.property.1⟩).property)
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun p : P=>p.val) (R.injective (Subtype.ext (val.trans (hl ht).symm)))
  have oldinj : Injective (Ribbon.old J) := fun x y e=>Subtype.ext (congrArg (fun z : J.boundary=>z.val.val) e)
  obtain ⟨h,ha,hb⟩:=paste (Ribbon.old J) (Ribbon.banks J) A B oldinj (Ribbon.banks_inj J) (oldinj.comp rev.injective)
    ((Ribbon.banks_inj J).comp flip.injective) (Ribbon.boundary_cover J) cov cross
  obtain ⟨E,hE⟩:=extend h
  have chosen (b : Bool) (t : I) : E ((Ribbon.edge J) b t)=(Ribbon.edge J) (!b) t :=
    (hE ((Ribbon.banks J) (b,t))).trans (congrArg Subtype.val (hb (b,t)))
  let out := (Ribbon.outside J).comp (⟨E,E.continuous⟩ : C(J.cut,J.cut))
  let ins := (Ribbon.band J).comp (⟨F,F.continuous⟩ : C(I×Ribbon.Width,I×Ribbon.Width))
  have cov' (p : X) : p∈range out ∨ p∈range ins := by
    rcases (Ribbon.cover J) p with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact Or.inl ⟨E.symm z,congrArg (Ribbon.outside J) (E.apply_symm_apply z)⟩
    · exact Or.inr ⟨F.symm z,congrArg (Ribbon.band J) (F.apply_symm_apply z)⟩
  have across (a : J.cut) (v : I×Ribbon.Width) : (Ribbon.outside J) a=(Ribbon.band J) v ↔ out a=ins v := by
    constructor
    · intro h
      obtain ⟨b,hv,ha⟩:=(Ribbon.bank_or_edge J) a v h
      have vc : v=(v.1,corner b):=Prod.ext rfl (Subtype.ext hv)
      change (E a).val=(Ribbon.band J) (F v)
      conv_rhs => rw [vc,swap]
      rw [ha,chosen]; rfl
    · intro h
      obtain ⟨b,hv,ha⟩:=(Ribbon.bank_or_edge J) (E a) (F v) h
      have e : v=(v.1,corner (!b)):=F.injective (by rw [sides,Bool.not_not]; exact Prod.ext (height _) (Subtype.ext hv))
      have ae : a=(Ribbon.edge J) (!b) v.1:=E.injective (by rw [ha,chosen,Bool.not_not,height])
      change a.val=(Ribbon.band J) v
      conv_rhs => rw [e]
      rw [ae]; rfl
  obtain ⟨H,left,right⟩:=paste (Ribbon.outside J) (Ribbon.band J) out ins Subtype.val_injective (Ribbon.band_inj J)
    (Subtype.val_injective.comp E.injective) ((Ribbon.band_inj J).comp F.injective) (Ribbon.cover J) cov' across
  refine ⟨H,?_⟩
  intro z
  rcases (Ribbon.cover J) z.val with ⟨a,az⟩|⟨⟨t,s⟩,az⟩
  · let v : J.rem:=⟨z.val,z.property,az ▸ a.property⟩
    have eqn : a=((Ribbon.old J) v).val:=Subtype.ext az
    exact (congrArg H az.symm).trans ((left a).trans (by
      change (E a).val=_
      rw [eqn,hE,ha]; rfl))
  · have ht: t=0 ∨ t=1:=(J.ends t s.val).mp (az ▸ z.property)
    exact (congrArg H az.symm).trans ((right (t,s)).trans ((ends t ht s).symm.trans
      (congrArg (fun k : P=>(R k).val) (Subtype.ext az))))

end EmbeddedSurfaces.Geometry.SurfaceSlit.Reflection
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Reflection.reglue
