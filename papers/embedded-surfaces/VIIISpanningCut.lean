import VIIIBoundaryClassification

/-! Cut out a closed rectangle around a proper arc. An arbitrary prescribed
boundary identification of the cut surfaces can be glued back through the
rectangle. The boundary identification is constructed here from the common
end coordinates of the two ribbons. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace EmbeddedSurfaces.Geometry.SurfaceSlit
open Seed Seed.ProductMarking Seed.PageBoundary Rim.History Rim.History.SpanningArc

private theorem common {D X Y : Type} [TopologicalSpace D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (f : C(D,X)) (g : C(D,Y)) (sf : Surjective f) (sg : Surjective g)
    (fib : ∀ a b, f a=f b ↔ g a=g b) : ∃ e : X ≃ₜ Y, ∀ a,e (f a)=g a := by
  let q:=IsQuotientMap.of_surjective_continuous sf f.continuous
  let q':=IsQuotientMap.of_surjective_continuous sg g.continuous
  let h:=q.lift g (fun {x y} eqn=>(fib x y).mp eqn)
  let k:=q'.lift f (fun {x y} eqn=>(fib x y).mpr eqn)
  have hf (a) : h (f a)=g a:=DFunLike.congr_fun (q.lift_comp g (fun {x y} eqn=>(fib x y).mp eqn)) a
  have kg (a) : k (g a)=f a:=DFunLike.congr_fun (q'.lift_comp f (fun {x y} eqn=>(fib x y).mpr eqn)) a
  refine ⟨⟨⟨h,k,?_,?_⟩,h.continuous,k.continuous⟩,hf⟩
  · rintro x; obtain ⟨a,rfl⟩:=sf x; rw [hf,kg]
  · rintro y; obtain ⟨a,rfl⟩:=sg y; rw [kg,hf]

private theorem paste {A B X Y : Type} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y]
    (l : C(A,X)) (r : C(B,X)) (l' : C(A,Y)) (r' : C(B,Y))
    (il : Injective l) (ir : Injective r) (il' : Injective l') (ir' : Injective r')
    (sx : ∀ x,x∈range l ∨ x∈range r) (sy : ∀ y,y∈range l' ∨ y∈range r')
    (cross : ∀ a b,l a=r b ↔ l' a=r' b) :
    ∃ e : X ≃ₜ Y,(∀a,e (l a)=l' a) ∧ ∀b,e (r b)=r' b := by
  let p : C(A⊕B,X):=⟨Sum.elim l r,l.continuous.sumElim r.continuous⟩
  let q : C(A⊕B,Y):=⟨Sum.elim l' r',l'.continuous.sumElim r'.continuous⟩
  have sp : Surjective p:=fun x=>by rcases sx x with ⟨a,rfl⟩|⟨b,rfl⟩; exact ⟨.inl a,rfl⟩; exact ⟨.inr b,rfl⟩
  have sq : Surjective q:=fun y=>by rcases sy y with ⟨a,rfl⟩|⟨b,rfl⟩; exact ⟨.inl a,rfl⟩; exact ⟨.inr b,rfl⟩
  obtain ⟨e,he⟩:=common p q sp sq (by
    rintro (a|b) (a'|b')
    · exact il.eq_iff.trans il'.eq_iff.symm
    · exact cross a b'
    · exact eq_comm.trans ((cross a' b).trans eq_comm)
    · exact ir.eq_iff.trans ir'.eq_iff.symm)
  exact ⟨e,fun a=>he (.inl a),fun b=>he (.inr b)⟩

variable {X : Type} [TopologicalSpace X] {P : Set X}
structure Ribbon (P : Set X) where
  chart : C(I×ℝ,X)
  embed : IsOpenEmbedding chart
  ends (t : I) (v : ℝ) : chart (t,v)∈P ↔ t=0 ∨ t=1
namespace Ribbon
variable (J : Ribbon P)
def cut : Set X := (J.chart '' (univ ×ˢ Ioo (-1:ℝ) 1))ᶜ
theorem closed : IsClosed J.cut := (J.embed.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl
instance [CompactSpace X] : CompactSpace J.cut := isCompact_iff_compactSpace.mp J.closed.isCompact
private def side (b : Bool) : ℝ:=if b then 1 else -1
private theorem side_inj : Injective side := by intro a b; cases a <;> cases b <;> norm_num [side]
private theorem side_mem (b : Bool) : side b∈Icc (-1:ℝ) 1 := by cases b <;> norm_num [side]
private theorem chart_mem (t : I) (s : ℝ) : J.chart (t,s)∈J.cut ↔ s∉Ioo (-1:ℝ) 1 := by
  constructor
  · intro H h; exact H ⟨(t,s),⟨mem_univ _,h⟩,rfl⟩
  · rintro h ⟨v,hv,eqn⟩
    have es : v.2=s := congrArg Prod.snd (J.embed.injective eqn)
    exact h (es ▸ hv.2)
private theorem at_side (b : Bool) (t : I) : J.chart (t,side b)∈J.cut := by
  rw [chart_mem]; cases b <;> norm_num [side]
private def edge (b : Bool) (t : I) : J.cut:=⟨_,J.at_side b t⟩
def boundary : Set J.cut := {p | p.val∈P ∨ ∃ b t,J.edge b t=p}
def rem : Set X:=P∩J.cut
private def old : C(J.rem,J.boundary):=
  ⟨fun p=>⟨⟨p.val,p.property.2⟩,Or.inl p.property.1⟩,by fun_prop⟩
private def banks : C(Bool×I,J.boundary):= ⟨fun v=>⟨J.edge v.1 v.2,Or.inr ⟨_,_,rfl⟩⟩,by
  apply Continuous.subtype_mk; apply Continuous.subtype_mk
  exact J.chart.continuous.comp (continuous_snd.prodMk ((continuous_of_discreteTopology : Continuous side).comp continuous_fst))⟩
private theorem banks_inj : Injective J.banks := by
  rintro ⟨b,t⟩ ⟨b',t'⟩ eqn
  have e:=J.embed.injective (congrArg (fun p : J.boundary=>p.val.val) eqn)
  exact Prod.ext (side_inj (congrArg Prod.snd e)) (congrArg Prod.fst e)
private theorem boundary_cover (x : J.boundary) : x∈range J.old ∨ x∈range J.banks := by
  rcases x.property with p|⟨b,t,eqn⟩
  · exact Or.inl ⟨⟨x.val,p,x.val.property⟩,rfl⟩
  · exact Or.inr ⟨(b,t),Subtype.ext eqn⟩

variable (K : Ribbon P)
def SameEnds := ∀ t : I,t=0 ∨ t=1 → ∀v : ℝ,J.chart (t,v)=K.chart (t,v)
private theorem rem_same (ends : J.SameEnds K) : J.rem=K.rem := by
  ext x
  have equiv (hp : x∈P) : x∈J.cut ↔ x∈K.cut := by
    apply not_congr; constructor
    · rintro ⟨⟨t,v⟩,h,rfl⟩; exact ⟨(t,v),h,(ends t ((J.ends t v).mp hp) v).symm⟩
    · rintro ⟨⟨t,v⟩,h,rfl⟩; exact ⟨(t,v),h,ends t ((K.ends t v).mp hp) v⟩
  exact ⟨fun h=>⟨h.1,(equiv h.1).mp h.2⟩,fun h=>⟨h.1,(equiv h.1).mpr h.2⟩⟩

variable [CompactSpace X] [T2Space X]
theorem boundary_homeo (pclosed : IsClosed P) (ends : J.SameEnds K) :
    ∃ H : J.boundary ≃ₜ K.boundary,
      (∀ z : J.rem,(H (J.old z)).val.val=z.val) ∧ ∀v,H (J.banks v)=K.banks v := by
  let : CompactSpace J.rem:=isCompact_iff_compactSpace.mp (pclosed.inter J.closed).isCompact
  let h:=Homeomorph.setCongr (J.rem_same K ends)
  let L : C(J.rem,K.boundary):=K.old.comp (h:C(J.rem,K.rem))
  have old_inj (M : Ribbon P) : Injective M.old:=fun x y e=>Subtype.ext (congrArg (fun a : M.boundary=>a.val.val) e)
  have cov (x : K.boundary) : x∈range L ∨ x∈range K.banks:=by
    rcases K.boundary_cover x with ⟨y,rfl⟩|v
    · exact Or.inl ⟨h.symm y,congrArg K.old (h.apply_symm_apply y)⟩
    · exact Or.inr v
  have across (a : J.rem) (v : Bool×I) : J.old a=J.banks v ↔ L a=K.banks v := by
    constructor
    · intro eqn
      have q : a.val=J.chart (v.2,side v.1):=congrArg (fun p : J.boundary=>p.val.val) eqn
      apply Subtype.ext; apply Subtype.ext
      exact q.trans (ends v.2 ((J.ends ..).mp (q ▸ a.property.1)) _)
    · intro eqn
      have q : a.val=K.chart (v.2,side v.1):=congrArg (fun p : K.boundary=>p.val.val) eqn
      apply Subtype.ext; apply Subtype.ext
      exact q.trans (ends v.2 ((K.ends ..).mp (q ▸ a.property.1)) _).symm
  obtain ⟨E,old_e,banks_e⟩:=paste J.old J.banks L K.banks (old_inj _) (J.banks_inj)
    ((old_inj K).comp h.injective) K.banks_inj J.boundary_cover cov across
  exact ⟨E,fun z=>congrArg (fun p : K.boundary=>p.val.val) (old_e z),banks_e⟩


private abbrev Width:=Icc (-1:ℝ) 1
private def band : C(I×Width,X):=⟨fun v=>J.chart (v.1,v.2.val),by fun_prop⟩
private def outside : C(J.cut,X):=⟨Subtype.val,continuous_subtype_val⟩
omit [CompactSpace X] in
private theorem band_inj : Injective J.band:=by
  intro a b e; have k:=J.embed.injective e
  exact Prod.ext (congrArg (fun u : I×ℝ=>u.1) k) (Subtype.ext (congrArg (fun u : I×ℝ=>u.2) k))
omit [CompactSpace X] in
private theorem cover (x : X) : x∈range J.outside ∨ x∈range J.band := by
  by_cases h : x∈J.cut
  · exact Or.inl ⟨⟨x,h⟩,rfl⟩
  · have h' : x∈J.chart '' (univ ×ˢ Ioo (-1:ℝ) 1):=Classical.not_not.mp h
    obtain ⟨⟨t,v⟩,⟨_,lo,hi⟩,rfl⟩:=h'
    exact Or.inr ⟨(t,⟨v,lo.le,hi.le⟩),rfl⟩
omit [CompactSpace X] in
private theorem bank_or_edge (x : J.cut) (v : I×Width) (e : x.val=J.band v) :
    ∃ b,v.2.val=side b ∧ x=J.edge b v.1 := by
  have n : v.2.val∉Ioo (-1:ℝ) 1:=(J.chart_mem ..).mp (e ▸ x.property)
  have ex : ∃ b,v.2.val=side b := by
    by_cases l : v.2.val= -1
    · exact ⟨false,l⟩
    · exact ⟨true,le_antisymm v.2.property.2 (le_of_not_gt (fun h=>n ⟨lt_of_le_of_ne v.2.property.1 (Ne.symm l),h⟩))⟩
  obtain ⟨b,eb⟩:=ex
  exact ⟨b,eb,Subtype.ext (e.trans (congrArg (fun s=>J.chart (v.1,s)) eb))⟩

/-- A homeomorphism on the rectangular complement with the indicated
boundary values extends over the rectangle and takes the core with its
original parametrization. All points of the physical outer boundary stay fixed. -/
theorem reglue (ends : J.SameEnds K) (E : J.cut ≃ₜ K.cut)
    (old : ∀ z : J.rem,(E (J.old z).val).val=z.val)
    (banks : ∀ b t,E (J.edge b t)=K.edge b t) :
    ∃ H : X ≃ₜ X, EqOn H id P ∧ ∀ t : I,H (J.chart (t,0))=K.chart (t,0) := by
  let L:=K.outside.comp (E : C(J.cut,K.cut))
  have cov (x : X) : x∈range L ∨ x∈range K.band := by
    rcases K.cover x with ⟨z,rfl⟩|p
    · exact Or.inl ⟨E.symm z,congrArg K.outside (E.apply_symm_apply z)⟩
    · exact Or.inr p
  have cross (a : J.cut) (v : I×Width) : J.outside a=J.band v ↔ L a=K.band v := by
    constructor
    · intro h
      obtain ⟨b,n,e⟩:=J.bank_or_edge a v h
      change (E a).val=K.chart (v.1,v.2.val); rw [e,banks,n]; rfl
    · intro h
      obtain ⟨b,n,e⟩:=K.bank_or_edge (E a) v h
      have eqn : a=J.edge b v.1:= E.injective (e.trans (banks b v.1).symm)
      change a.val=J.chart (v.1,v.2.val); rw [eqn,n]; rfl
  obtain ⟨H,Hl,Hr⟩:=paste J.outside J.band L K.band Subtype.val_injective J.band_inj
    (Subtype.val_injective.comp E.injective) K.band_inj J.cover cov cross
  refine ⟨H,?_,fun t=>Hr (t,⟨0,by norm_num⟩)⟩
  intro x hx
  rcases J.cover x with ⟨z,rfl⟩|⟨v,rfl⟩
  · exact (Hl z).trans (old ⟨z.val,hx,z.property⟩)
  · exact (Hr v).trans (ends v.1 ((J.ends ..).mp hx) _).symm

end Ribbon
open BoundaryCircles
private abbrev param (r : ℕ):=CircuitIndex.Color (2*r+1) × Clock
private abbrev poly (r : ℕ):=Page (2*r+1)
private abbrev edge (r : ℕ):=perimeter (2*r+1)
private abbrev strips (r : ℕ):=Ribbon (edge r)

def DistinctEnds {r} (J : strips r) : Prop :=
  ∃ x y : param r,x.1≠y.1 ∧ J.chart (0,0)=point r x ∧ J.chart (1,0)=point r y

/-- Local straightening of a single proper embedded arc with fixed
parametrization and common end collars prescribed before the arc is given. -/
def LocalRectangles : Prop :=
  ∀ (r : ℕ) (x y : param r),x.1≠y.1 →
    ∃ U V : C(ℝ,poly r),∀ a : Path (point r x) (point r y),IsEmbedding a → Proper a →
      ∃ J : strips r,(∀ t : I,J.chart (t,0)=a t) ∧
        (∀ v,J.chart (0,v)=U v) ∧ ∀ v,J.chart (1,v)=V v

/-- Relative classification for the compact complements obtained by deleting
an open rectangular strip between distinct boundary components. It quantifies
over every boundary homeomorphism, before any spanning-arc comparison. -/
def SlitClassification : Prop :=
  ∀ (r : ℕ) (J K : strips r),DistinctEnds J → DistinctEnds K →
    ∀ H : J.boundary ≃ₜ K.boundary,∃ E : J.cut ≃ₜ K.cut,
      ∀ p : J.boundary,E p.val=(H p).val

/-- Classification of the two slit surfaces as compact pairs, with no
parametrization of their remaining boundary. -/
def UnmarkedSlits : Prop :=
  ∀ (r : ℕ) (J K : strips r),DistinctEnds J → DistinctEnds K →
    ∃ e : J.cut ≃ₜ K.cut,∀ p,p∈J.boundary ↔ e p∈K.boundary

/-- Every self-homeomorphism of the single boundary component extends.
Both orientation signs are allowed for a compact orientable surface. -/
def SlitExtension : Prop :=
  ∀ (r : ℕ) (J : strips r),DistinctEnds J → ∀ h : J.boundary ≃ₜ J.boundary,
    ∃ H : J.cut ≃ₜ J.cut,∀ p : J.boundary,H p.val=(h p).val

theorem slit_classification (unmarked : UnmarkedSlits) (extend : SlitExtension) :
    SlitClassification := by
  intro r J K dj dk H
  obtain ⟨e,he⟩:=unmarked r J K dj dk
  let f : J.boundary ≃ₜ K.boundary:=e.subtype he
  obtain ⟨E,hE⟩:=extend r K dk (f.symm.trans H)
  refine ⟨e.trans E,?_⟩
  intro p
  exact (hE (f p)).trans (congrArg (fun z : J.boundary=>(H z).val) (f.symm_apply_apply p))

theorem transitivity (localRects : LocalRectangles) (classify : SlitClassification) :
    SpanningArc.Transitivity := by
  intro r x y ne a b ea eb pa pb
  let :=PerimeterArcs.page_t2 (2*r+1)
  obtain ⟨U,V,rect⟩:=localRects r x y ne
  obtain ⟨J,ja,ju,jv⟩:=rect a ea pa
  obtain ⟨K,kb,ku,kv⟩:=rect b eb pb
  have same : J.SameEnds K:=by
    rintro t (rfl|rfl) v
    · exact (ju v).trans (ku v).symm
    · exact (jv v).trans (kv v).symm
  have closed : IsClosed (edge r) := by
    have eqn : edge r=range (fun p : (perimeter (2*r+1))=>p.val):=Subtype.range_coe.symm
    rw [eqn]
    have compact : CompactSpace (perimeter (2*r+1)):=(BoundaryCircles.equivalence (2*r+1) (by omega)).symm.compactSpace
    exact isCompact_range continuous_subtype_val |>.isClosed
  obtain ⟨H,old,banks⟩:=J.boundary_homeo K closed same
  obtain ⟨E,ext⟩:=classify r J K ⟨x,y,ne,(ja 0).trans a.source,(ja 1).trans a.target⟩
    ⟨x,y,ne,(kb 0).trans b.source,(kb 1).trans b.target⟩ H
  obtain ⟨F,fix,core⟩:=J.reglue K same E
    (fun z=>(congrArg Subtype.val (ext (J.old z))).trans (old z))
    (fun c t=>(ext (J.banks (c,t))).trans (congrArg Subtype.val (banks (c,t))))
  refine ⟨F,fix,?_⟩
  rw [←range_comp]
  exact congrArg range (funext fun t=>(congrArg F (ja t).symm).trans ((core t).trans (kb t)))

end EmbeddedSurfaces.Geometry.SurfaceSlit
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Ribbon.boundary_homeo
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Ribbon.reglue
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.transitivity
