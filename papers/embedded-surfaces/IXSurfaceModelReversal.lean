import IXSurfaceRibbonReflection
import IXSurfaceStripInterpolation
import VIIINativeCollars

/-! Simultaneous orientation reversal on the two boundary components of the
actual compact odd page follows by extending on the surface slit along β. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace EmbeddedSurfaces.Geometry.SurfaceSlit.Reflection
open Seed ProductMarking PageBoundary BoundaryCircles SurfaceBanks Rim.History.SpanningArc
open private SurfaceBanks.angle SurfaceBanks.component from VIIIBoundaryClassification
open private Relative.endTime from VIIIRelativeSurface
open private endpoint corner from IXSurfaceRibbonReflection
open private Ribbon.band Ribbon.Width from VIIISpanningCut

private def coordinate (r : ℕ) : Bool×Circle ≃ₜ CircuitIndex.Color (2*r+1) × Clock := by
  let f (p : Bool×Circle):=(SurfaceBanks.component r p.1,SurfaceBanks.angle r p.1 p.2)
  have hf : Continuous f:=by
    apply continuous_prod_of_discrete_left.mpr; intro b
    exact (continuous_const (y:=SurfaceBanks.component r b)).prodMk (SurfaceBanks.angle r b).continuous
  have ci : Injective (SurfaceBanks.component r):=by
    intro a b h; cases a <;> cases b <;> try rfl
    all_goals have m:=congrArg Fin.val h; norm_num [SurfaceBanks.component,VerticalAnnuli.second] at m
  have sur (k : CircuitIndex.Color (2*r+1)) : ∃b,SurfaceBanks.component r b=k:=by
    by_cases h : k.val=0
    · exact ⟨true,Fin.ext h.symm⟩
    · have H:=k.isLt; change k.val<1+(2*r+1)%2 at H
      exact ⟨false,Fin.ext (by change 1=k.val; omega)⟩
  refine Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨?_,?_⟩) hf
  · rintro ⟨a,z⟩ ⟨b,w⟩ eqn
    obtain rfl : a=b:=ci (congrArg Prod.fst eqn)
    exact Prod.ext rfl ((SurfaceBanks.angle r a).injective (congrArg Prod.snd eqn))
  · rintro ⟨i,z⟩; obtain ⟨b,rfl⟩:=sur i
    exact ⟨(b,(SurfaceBanks.angle r b).symm z),Prod.ext rfl ((SurfaceBanks.angle r b).apply_symm_apply z)⟩

def bankParam (r : ℕ) : Bool×Circle ≃ₜ perimeter (2*r+1) :=
  ((coordinate r).trans (VerticalAnnuli.boundary _ (by omega))).trans (PerimeterArcs.sideEquiv _)

theorem bankParam_val (r : ℕ) (b : Bool) (z : Circle) : (bankParam r (b,z)).val=model r b z:=rfl

private theorem framed (r : ℕ) (J : Ribbon (perimeter (2*r+1)))
    (first : ∃z,J.chart (0,0)=model r false z) (last : ∃z,J.chart (1,0)=model r true z)
    (ext : ∀ h : J.boundary≃ₜJ.boundary,∃ E : J.cut≃ₜJ.cut, ∀z : J.boundary,E z.val=(h z).val) :
    ReversesBanks (model r) := by
  let :=PerimeterArcs.page_t2 (2*r+1)
  let e:=bankParam r
  let path (b : Bool) : C(ℝ,Bool×Circle):=(e.symm:C(perimeter (2*r+1),Bool×Circle)).comp (Relative.trace J b)
  have at0 (b : Bool) : (path b 0).1=b := by
    have ex : ∃z,J.chart (Relative.endTime b,0)=model r b z:=by cases b; exact first; exact last
    obtain ⟨z,eqn⟩:=ex
    have pe : Relative.trace J b 0=e (b,z) := Subtype.ext (eqn.trans (bankParam_val ..).symm)
    change (e.symm (Relative.trace J b 0)).1=b
    rw [pe,e.symm_apply_apply]
  let f (b : Bool) : C(ℝ,Circle):=⟨fun s=>(path b s).2, continuous_snd.comp (path b).continuous⟩
  have pin (b : Bool) (s : ℝ) : (path b s).1=b :=
    (TotallyDisconnectedSpace.eq_of_continuous _ (continuous_fst.comp (path b).continuous) s 0).trans (at0 b)
  have coords (b : Bool) (s : ℝ) : e (b,f b s)=Relative.trace J b s := by
    rw [←e.apply_symm_apply (Relative.trace J b s)]
    exact congrArg e (Prod.ext (pin b s).symm rfl)
  have fi (b : Bool) : Injective (f b) := fun x y eqn=>(Relative.trace_open J b).injective
    ((coords b x).symm.trans ((congrArg (fun z=>e (b,z)) eqn).trans (coords b y)))
  let v (b : Bool) := mirror (f b (-1)) (f b 1)
  choose u decreasing low high matchEnd using fun b=>arc (f b) (fi b)
  obtain ⟨F,height,swapLo,swapHi,beginAt,endAt⟩:=rectangle _ _ (decreasing false) (decreasing true)
    (low false) (high false) (low true) (high true)
  let flip : Bool×Circle ≃ₜ Bool×Circle:={
    toFun p:=(p.1,v p.1 p.2)
    invFun p:=(p.1,(v p.1).symm p.2)
    left_inv p:=Prod.ext rfl ((v p.1).symm_apply_apply _)
    right_inv p:=Prod.ext rfl ((v p.1).apply_symm_apply _)
    continuous_toFun:=continuous_prod_of_discrete_left.mpr (fun b=>continuous_const.prodMk (v b).continuous)
    continuous_invFun:=continuous_prod_of_discrete_left.mpr (fun b=>continuous_const.prodMk (v b).symm.continuous) }
  let R:= (e.symm.trans flip).trans e
  have reflectTrace (b : Bool) (s : Width) :
      R (Relative.trace J b s.val)=Relative.trace J b (u b s).val := by
    rw [←coords,←coords]
    change e (flip (e.symm (e _)))=e _
    rw [e.symm_apply_apply]
    exact congrArg e (Prod.ext rfl (matchEnd b s).symm)
  have bounds (t : I) (b : Bool) : F (t,corner b)=(t,corner (!b)) := by
    cases b; exact swapLo t; exact swapHi t
  have ac (t : I) (ht : t=0 ∨ t=1) (s : Width) :
      (R (endpoint J t ht s.val)).val=(Ribbon.band J) (F (t,s)) := by
    rcases ht with rfl|rfl
    · rw [beginAt]; exact congrArg Subtype.val (reflectTrace false s)
    · rw [endAt]; exact congrArg Subtype.val (reflectTrace true s)
  have closedP : IsClosed (perimeter (2*r+1)) := by
    let : CompactSpace (perimeter (2*r+1)):=e.compactSpace
    simpa only [Subtype.range_coe] using (isCompact_range (continuous_subtype_val (p:=(·∈perimeter (2*r+1))))).isClosed
  obtain ⟨H,hon⟩:=reglue J closedP R F height bounds ac ext
  refine ⟨H,v,fun b=>mirror_degree _ _,?_⟩
  intro b z
  rw [←bankParam_val,←bankParam_val]
  refine (hon (e (b,z))).trans ?_
  change (e (flip (e.symm (e (b,z))))).val=_
  rw [e.symm_apply_apply]; rfl

attribute [local irreducible] ProductMarking.actual PageBoundary.south OddAccess.q₂ OddAccess.beta

/-- An oriented ribbon is needed only around the explicit arc β. The
boundary homeomorphism of its slit is constructed before using extension. -/
theorem model_reversal (ribbons : Relative.OrientedRibbons) (slit : SlitExtension) :
    ModelReversal := by
  intro r
  let g:=2*r+1
  let x : CircuitIndex.Color g × Clock := (VerticalAnnuli.second r,((1/2:ℝ):Clock))
  let y : CircuitIndex.Color g × Clock := (0,0)
  have ne : x.1≠y.1:=by intro e; have h:=congrArg Fin.val e; change 1=0 at h; omega
  have pext {u v : Page g} (h : ((actual g).symm (u,0)).val=((actual g).symm (v,0)).val) : u=v :=
    congrArg Prod.fst ((actual g).symm.injective (Subtype.ext h))
  have hx : point r x=(OddAccess.q₂ r).val:=pext (VerticalAnnuli.second_fiber r 0)
  have hy : point r y=south g:=pext (VerticalAnnuli.first_fiber g (by omega) 0)
  let a : Path (point r x) (point r y):=(OddAccess.beta r).symm.cast hx hy
  let :=PerimeterArcs.page_t2 (2*r+1)
  have ea : IsEmbedding a := (((OddAccess.beta r).continuous.isClosedEmbedding (OddAccess.injective r)).isEmbedding).comp unitInterval.symmHomeomorph.isEmbedding
  have pa : Proper a:=by
    intro t t₀ t₁
    apply OddAccess.interior_avoids r (unitInterval.symm t)
    change 0<1-(t:ℝ) ∧ 1-(t:ℝ)<1
    constructor <;> linarith
  obtain ⟨_,charts⟩:=ribbons r x y ne
  obtain ⟨J,along,_⟩:=charts a ea pa
  have ab:= (along 0).trans a.source
  have ae:= (along 1).trans a.target
  have start : ∃ z,J.chart (0,0)=model r false z := by
    refine ⟨(SurfaceBanks.angle r false).symm x.2,ab.trans ?_⟩
    change (VerticalAnnuli.boundary _ _ (x.1,x.2)).val=(VerticalAnnuli.boundary _ _ (x.1,SurfaceBanks.angle r false ((SurfaceBanks.angle r false).symm x.2))).val
    rw [Homeomorph.apply_symm_apply]
  have finish : ∃ z,J.chart (1,0)=model r true z := by
    refine ⟨(SurfaceBanks.angle r true).symm y.2,ae.trans ?_⟩
    change (VerticalAnnuli.boundary _ _ (y.1,y.2)).val=(VerticalAnnuli.boundary _ _ (y.1,SurfaceBanks.angle r true ((SurfaceBanks.angle r true).symm y.2))).val
    rw [Homeomorph.apply_symm_apply]
  exact framed r J start finish (slit r J ⟨x,y,ne,ab,ae⟩)

end EmbeddedSurfaces.Geometry.SurfaceSlit.Reflection
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Reflection.bankParam_val
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Reflection.model_reversal
