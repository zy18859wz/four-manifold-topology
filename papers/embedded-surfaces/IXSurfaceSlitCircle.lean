import IXSurfaceSlitCircleArc
import IXSurfaceSlitConnectivity
import EmbeddedSurfaces.Topology.FourEdgeCircle

/-! The physical boundary of a rectangle cut joining different components
of a two-circle perimeter is exactly one embedded circle. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
namespace EmbeddedSurfaces.Geometry.SurfaceSlit.Connectivity
open RimIncidence
open private Relative.endTime from VIIIRelativeSurface
open private traceSide sameSide from IXSurfaceSlitBoundary
open private Ribbon.side Ribbon.edge Ribbon.at_side from VIIISpanningCut
variable {X : Type} [TopologicalSpace X] {P : Set X} (J : Ribbon P) (E : P ≃ₜ Bool×Circle)

private def color (b : Bool) := (traceSide J E b 0).1
private def rest (b : Bool) : Set X :=
  {x | x∈J.cut ∧ ∃ z : P,z.val=x ∧ (E z).1=color J E b}
private theorem different (ne : color J E false ≠ color J E true) : Injective (color J E) := by
  intro a b h; cases a <;> cases b <;> try rfl
  · exact False.elim (ne h)
  · exact False.elim (ne h.symm)

private theorem leftover (ne : color J E false≠color J E true) (b : Bool) :
    ∃ p : Path (J.chart (Relative.endTime b,-1)) (J.chart (Relative.endTime b,1)),
      Injective p ∧ range p=rest J E b := by
  let f : C(ℝ,Circle):=⟨fun s=>(traceSide J E b s).2,continuous_snd.comp (E.continuous.comp (Relative.trace J b).continuous)⟩
  let h : C(Circle,P):=⟨fun z=>E.symm (color J E b,z), E.symm.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hit (s : ℝ) : h (f s)=Relative.trace J b s := by
    exact E.symm_apply_eq.mpr (Prod.ext (sameSide J E b s).symm rfl)
  have inj: Injective f:=fun x y eqn=>(Relative.trace_open J b).injective ((hit x).symm.trans ((congrArg h eqn).trans (hit y)))
  obtain ⟨d,id,cover⟩:=closed_complementary_arc f inj
  let p: Path (J.chart (Relative.endTime b,-1)) (J.chart (Relative.endTime b,1)):=
    ((d.map h.continuous).map continuous_subtype_val).cast (congrArg Subtype.val (hit (-1))).symm
      (congrArg Subtype.val (hit 1)).symm
  have pi : Injective p:=by
    intro x y e; apply id
    exact congrArg Prod.snd (E.symm.injective (Subtype.ext e : h (d x)=h (d y)))
  have colored (u : I) : (E (h (d u))).1=color J E b  := by
    change (E (E.symm (color J E b,d u))).1=_; rw [E.apply_symm_apply]
  refine ⟨p,pi,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t,rfl⟩
    refine ⟨?_,h (d t),rfl,colored t⟩
    rintro ⟨⟨u,s⟩,⟨_,within⟩,bad⟩
    have endp : u=0 ∨ u=1:=(J.ends u s).mp (bad ▸ (h (d t)).property)
    obtain ⟨k,hk⟩ : ∃k,u=Relative.endTime k:=by rcases endp with rfl|rfl; exact ⟨false,rfl⟩; exact ⟨true,rfl⟩
    subst u
    have eqn : Relative.trace J k s=h (d t):=Subtype.ext bad
    obtain rfl : k=b:=different J E ne ((sameSide J E k s).symm.trans ((congrArg (fun x : P=>(E x).1) eqn).trans (colored t)))
    have off : d t∉ f '' Ioo (-1:ℝ) 1:=by
      change d t ∈ (f '' Ioo (-1:ℝ) 1)ᶜ; rw [←cover]; exact mem_range_self t
    exact off ⟨s,within,congrArg Prod.snd ((congrArg E eqn).trans (E.apply_symm_apply _))⟩
  · rintro x ⟨inCut,z,zx,bz⟩
    have off : (E z).2∉f '' Ioo (-1:ℝ) 1:=by
      rintro ⟨s,hs,eqn⟩
      have same : Relative.trace J b s=z:=E.injective (Prod.ext ((sameSide ..).trans bz.symm) eqn)
      exact inCut ⟨(Relative.endTime b,s),⟨mem_univ _,hs⟩,(congrArg Subtype.val same).trans zx⟩
    obtain ⟨t,ht⟩:=show (E z).2∈range d from cover.symm ▸ off
    refine ⟨t,?_⟩
    have same : h (d t)=z:= E.symm_apply_eq.mpr (Prod.ext bz.symm ht)
    exact (congrArg Subtype.val same).trans zx

private def longitudinal (b : Bool) : Path (J.chart (0,Ribbon.side b)) (J.chart (1,Ribbon.side b)) where
  toFun t:=J.chart (t,Ribbon.side b)
  continuous_toFun:=J.chart.continuous.comp (continuous_id.prodMk continuous_const)
  source':=rfl
  target':=rfl

private theorem range_turn {Y : Type} [TopologicalSpace Y] {x : Y} (h : Path x x) :
    range (FourEdgeCircle.turn h)=range h := by
  ext y; constructor
  · rintro ⟨z,rfl⟩
    let q:=AddCircle.equivIco (1:ℝ) 0 z
    let t : I:=⟨q.val,q.property.1,by have H:=q.property.2; simpa using H.le⟩
    have e : (t.val:AddCircle (1:ℝ))=z:=AddCircle.coe_equivIco
    exact ⟨t,(FourEdgeCircle.turn_at h t).symm.trans (congrArg (FourEdgeCircle.turn h) e)⟩
  · rintro ⟨t,rfl⟩; exact ⟨(t.val:AddCircle (1:ℝ)),FourEdgeCircle.turn_at h t⟩

/-- Each point of the old perimeter left by the cut and every point on
either long side occurs exactly once in the circular parametrization. -/
theorem boundary_circle [T2Space X]
    (distinct : (E (Relative.trace J false 0)).1 ≠ (E (Relative.trace J true 0)).1) :
    Nonempty (J.boundary ≃ₜ Circle) := by
  choose ends emb cover using leftover J E distinct
  let edge:=longitudinal J
  have ei (b : Bool) : Injective (edge b) := fun t s e=>congrArg Prod.fst (J.embed.injective e)
  have cross (b k : Bool) (t u : I) (eqn : ends b t=edge k u) :
      t=Relative.endTime k ∧ u=Relative.endTime b := by
    obtain ⟨_,z,zx,cz⟩:= show ends b t∈rest J E b from cover b ▸ mem_range_self t
    have zx' : z.val=J.chart (u,Ribbon.side k):=zx.trans eqn
    have atEnd := (J.ends u (Ribbon.side k)).mp (zx' ▸ z.property)
    obtain ⟨c,hc⟩ : ∃c,u=Relative.endTime c:=by rcases atEnd with rfl|rfl; exact ⟨false,rfl⟩; exact ⟨true,rfl⟩
    subst u
    have ev : z=Relative.trace J c (Ribbon.side k):=Subtype.ext zx'
    obtain rfl : b=c:=different J E distinct (cz.symm.trans ((congrArg (fun p : P=>(E p).1) ev).trans (sameSide ..)))
    refine ⟨(emb b ?_),rfl⟩
    cases k
    · exact eqn.trans (ends b).source.symm
    · exact eqn.trans (ends b).target.symm
  have disEnd (u v : I) : ends false u ≠ ends true v := by
    intro eqn
    obtain ⟨_,x,hx,cx⟩ := show ends false u∈rest J E false from cover false ▸ mem_range_self u
    obtain ⟨_,y,hy,cy⟩ := show ends true v∈rest J E true from cover true ▸ mem_range_self v
    exact distinct (cx.symm.trans ((congrArg (fun z : P=>(E z).1) (Subtype.ext (hx.trans (eqn.trans hy.symm)) : x=y)).trans cy))
  have disLong (t u : I) : edge true t ≠ edge false u:=by
    intro h; have bad:=congrArg Prod.snd (J.embed.injective h)
    change (1:ℝ)= -1 at bad; linarith
  let c0:=FourEdgeCircle.turn (((ends false).trans (edge true)).trans ((edge false).trans (ends true)).symm)
  have ce : IsEmbedding c0:= FourEdgeCircle.four (ends false) (edge true) (edge false) (ends true)
    (emb false) (ei true) (ei false) (emb true)
    (fun _ _=>cross false true _ _) (fun t u h=>(cross true false u t h.symm).symm)
    (fun _ _=>cross false false _ _) (fun t u h=>(cross true true u t h.symm).symm) disEnd disLong
  have ranges : range c0 = (rest J E false ∪ range (edge true)) ∪ (range (edge false) ∪ rest J E true):=by
    unfold c0; rw [range_turn,Path.trans_range,Path.symm_range,Path.trans_range,Path.trans_range,cover,cover]
  have image : range c0=range (fun z : J.boundary=>z.val.val) := by
    rw [ranges]; ext x; constructor
    · rintro ((⟨inCut,z,rfl,_⟩|⟨t,rfl⟩)|(⟨t,rfl⟩|⟨inCut,z,rfl,_⟩))
      · exact ⟨⟨⟨z.val,inCut⟩,Or.inl z.property⟩,rfl⟩
      · exact ⟨⟨Ribbon.edge J true t,Or.inr ⟨true,t,rfl⟩⟩,rfl⟩
      · exact ⟨⟨Ribbon.edge J false t,Or.inr ⟨false,t,rfl⟩⟩,rfl⟩
      · exact ⟨⟨⟨z.val,inCut⟩,Or.inl z.property⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      rcases z.property with inP|⟨b,t,eqn⟩
      · have which : (E ⟨z.val.val,inP⟩).1=color J E false ∨ (E ⟨z.val.val,inP⟩).1=color J E true := by
          have all (a b c : Bool) : a≠b → c=a ∨ c=b:=by decide +revert
          exact all _ _ _ distinct
        rcases which with e|e
        · exact Or.inl (Or.inl ⟨z.val.property,⟨_,inP⟩,rfl,e⟩)
        · exact Or.inr (Or.inr ⟨z.val.property,⟨_,inP⟩,rfl,e⟩)
      · cases b
        · exact Or.inr (Or.inl ⟨t,congrArg Subtype.val eqn⟩)
        · exact Or.inl (Or.inr ⟨t,congrArg Subtype.val eqn⟩)
  have be : IsEmbedding (fun z : J.boundary=>z.val.val):=IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  exact ⟨((be.toHomeomorph.trans (Homeomorph.setCongr image.symm)).trans ce.toHomeomorph.symm).trans angleEquiv⟩

end EmbeddedSurfaces.Geometry.SurfaceSlit.Connectivity
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Connectivity.boundary_circle
