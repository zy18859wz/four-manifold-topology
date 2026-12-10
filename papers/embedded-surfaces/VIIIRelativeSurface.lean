import VIIISpanningCut
import Batteries.Tactic.OpenPrivate
import Mathlib.Order.Interval.Set.IsoIoo

/-! A germ-oriented ribbon around each proper spanning arc suffices. For a
pair of arcs the transverse coordinates are shrunk, inverted at the ends,
and interpolated over the interval before the slit surfaces are reglued. -/
noncomputable section
open Set Function Topology ContinuousMap Filter
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace EmbeddedSurfaces.Geometry.SurfaceSlit.Relative

private theorem triangular {Z : Type} [TopologicalSpace Z] (f : Z × ℝ → ℝ) (hc : Continuous f)
    (inc : ∀ t,StrictMono (fun v=>f (t,v))) : IsOpenEmbedding (fun w : Z × ℝ=>(w.1,f w)) := by
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨continuous_fst.prodMk hc,?_,?_⟩
  · rintro ⟨t,x⟩ ⟨u,y⟩ eqn
    obtain rfl : t=u:=congrArg Prod.fst eqn
    exact Prod.ext rfl ((inc _).injective (congrArg Prod.snd eqn))
  · intro O op
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨⟨t,x⟩,mem,rfl⟩
    obtain ⟨U,V,oU,oV,ut,xv,sub⟩:=isOpen_prod_iff.mp op t x mem
    obtain ⟨δ,pos,small⟩:=Metric.isOpen_iff.mp oV x xv
    let l:=x-δ
    let r:=x+δ
    let N : Set (Z×ℝ):={w | w.1∈U ∧ f (w.1,l)<w.2 ∧ w.2<f (w.1,r)}
    have cont (c : ℝ) : Continuous (fun w : Z×ℝ=>f (w.1,c)):=hc.comp (continuous_fst.prodMk continuous_const)
    refine ⟨N,?_,(oU.preimage continuous_fst).inter ((isOpen_lt (cont l) continuous_snd).inter
      (isOpen_lt continuous_snd (cont r))),ut,inc t (by dsimp [l]; linarith),inc t (by dsimp [r]; linarith)⟩
    rintro ⟨u,y⟩ ⟨uu,lo,hi⟩
    obtain ⟨v,hv,eqn⟩:=intermediate_value_Ioo (by dsimp [l,r]; linarith : l≤r)
      ((hc.comp (continuous_const.prodMk (continuous_id : Continuous (id : ℝ→ℝ)))).continuousOn
        (f:=fun v=>f (u,v))) (show _∈Ioo _ _ from ⟨lo,hi⟩)
    have vm : v∈V:=small (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; exact
      ⟨by dsimp [l] at hv; linarith [hv.1],by dsimp [r] at hv; linarith [hv.2]⟩)
    exact ⟨(u,v),sub ⟨uu,vm⟩,Prod.ext rfl eqn⟩

private def compression (d : ℝ) (v : ℝ):=d * ((orderIsoIooNegOneOne ℝ v : Ioo (-1:ℝ) 1) : ℝ)
private theorem compression_zero (d : ℝ) : compression d 0=0:=by
  change d*((orderIsoIooNegOneOne ℝ 0).val)=0
  have h : (orderIsoIooNegOneOne ℝ (0:ℝ)).val=0:=by
    unfold orderIsoIooNegOneOne
    change (0:ℝ)/(1+|0|)=0
    simp
  rw [h,mul_zero]
private theorem compression_cont (d : ℝ) : Continuous (compression d):=
  continuous_const.mul (continuous_subtype_val.comp (orderIsoIooNegOneOne ℝ).continuous)
private theorem compression_mono {d : ℝ} (pos : 0<d) : StrictMono (compression d):=
  fun _ _ h=>mul_lt_mul_of_pos_left ((orderIsoIooNegOneOne ℝ).strictMono h) pos
private theorem compression_mem {d : ℝ} (pos : 0<d) (v : ℝ) : compression d v∈Metric.ball (0:ℝ) d:=by
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,compression,abs_mul,abs_of_pos pos]
  exact (mul_lt_iff_lt_one_right pos).mpr (abs_lt.mpr (orderIsoIooNegOneOne ℝ v).property)

variable {X : Type} [TopologicalSpace X] {P : Set X}
private def endTime (b : Bool) : I:=if b then 1 else 0
def trace (J : Ribbon P) (b : Bool) : C(ℝ,P) :=
  ⟨fun v=>⟨J.chart (endTime b,v),(J.ends ..).mpr (by cases b <;> simp [endTime])⟩,
    (J.chart.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem trace_open (J : Ribbon P) (b : Bool) : IsOpenEmbedding (trace J b) := by
  have emb : IsEmbedding (trace J b):=IsEmbedding.subtypeVal.of_comp_iff.mp
    (J.embed.isEmbedding.comp (isEmbedding_prodMkRight (endTime b)))
  have op : IsOpen ({endTime (!b)}ᶜ : Set I):=isClosed_singleton.isOpen_compl
  let U : Set X:=J.chart '' (({endTime (!b)}ᶜ : Set I) ×ˢ univ)
  have oU : IsOpen U:=J.embed.isOpenMap _ (op.prod isOpen_univ)
  have range_eq : range (trace J b)=Subtype.val ⁻¹' U:=by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      refine ⟨(endTime b,z),⟨?_,mem_univ _⟩,rfl⟩
      cases b <;> simp [endTime]
    · rintro ⟨⟨t,v⟩,⟨ne,_⟩,eqn⟩
      have ht : t=0 ∨ t=1:=(J.ends t v).mp (eqn ▸ x.property)
      have same : t=endTime b:= by rcases ht with rfl|rfl <;> cases b <;> simp_all [endTime]
      subst t
      exact ⟨v,Subtype.ext eqn⟩
  exact ⟨emb,range_eq ▸ oU.preimage continuous_subtype_val⟩

structure EndCharts (P : Set X) where
  map : Bool→C(ℝ,P)
  open_map : ∀ b,IsOpenEmbedding (map b)

def transition (E : EndCharts P) (J : Ribbon P) (b : Bool) : OpenPartialHomeomorph ℝ ℝ :=
  ((E.open_map b).toOpenPartialHomeomorph _).trans ((trace_open J b).toOpenPartialHomeomorph _).symm

/-- Only the sign of the local change between the two oriented boundary
coordinates is specified. The width can vary with each arc and each end. -/
def PositiveEnds (E : EndCharts P) (J : Ribbon P) : Prop :=
  ∀ b, 0∈(transition E J b).source ∧ transition E J b 0=0 ∧
    ∃ U∈𝓝 (0:ℝ),StrictMonoOn (transition E J b) U

private theorem transition_eq (E : EndCharts P) (J : Ribbon P) (b : Bool) {v : ℝ}
    (m : v∈(transition E J b).source) : trace J b (transition E J b v)=E.map b v :=
  ((trace_open J b).toOpenPartialHomeomorph _).right_inv m.2

private theorem fit {E : EndCharts P} {J : Ribbon P} (h : PositiveEnds E J) :
    ∃ d : ℝ,0<d ∧ ∀ b,Metric.ball (0:ℝ) d ⊆ (transition E J b).source ∧
      StrictMonoOn (transition E J b) (Metric.ball 0 d) := by
  have one (b : Bool) : ∃ d : ℝ,0<d ∧ Metric.ball (0:ℝ) d ⊆ (transition E J b).source ∧
      StrictMonoOn (transition E J b) (Metric.ball 0 d):=by
    obtain ⟨m,_,U,near,mono⟩:=h b
    obtain ⟨d,pos,small⟩:=Metric.mem_nhds_iff.mp (inter_mem ((transition E J b).open_source.mem_nhds m) near)
    exact ⟨d,pos,fun x hx=>(small hx).1,mono.mono (fun x hx=>(small hx).2)⟩
  obtain ⟨a,pa,ma,ia⟩:=one false
  obtain ⟨b,pb,mb,ib⟩:=one true
  refine ⟨min a b,lt_min pa pb,?_⟩
  intro k
  cases k
  · have s:=Metric.ball_subset_ball (x:=(0:ℝ)) (min_le_left a b)
    exact ⟨s.trans ma,ia.mono s⟩
  · have s:=Metric.ball_subset_ball (x:=(0:ℝ)) (min_le_right a b)
    exact ⟨s.trans mb,ib.mono s⟩

private theorem shrink {E : EndCharts P} (J : Ribbon P) (h : PositiveEnds E J) {d : ℝ} (pos : 0<d)
    (fits : ∀ b,Metric.ball (0:ℝ) d ⊆ (transition E J b).source ∧
      StrictMonoOn (transition E J b) (Metric.ball 0 d)) :
    ∃ K : Ribbon P,(∀ t : I,K.chart (t,0)=J.chart (t,0)) ∧
      ∀ b v,trace K b v=E.map b (compression d v) := by
  let a (b : Bool) (v : ℝ):=transition E J b (compression d v)
  have sm b v:= (fits b).1 (compression_mem pos v)
  have ca (b : Bool) : Continuous (a b):=(transition E J b).continuousOn.comp_continuous (compression_cont d) (sm b)
  have ma (b : Bool) : StrictMono (a b):=fun x y hxy=>(fits b).2 (compression_mem pos x) (compression_mem pos y) (compression_mono pos hxy)
  have za (b : Bool) : a b 0=0:=by dsimp only [a]; rw [compression_zero]; exact (h b).2.1
  let F (w : I×ℝ):=(1-w.1.val)*a false w.2+w.1.val*a true w.2
  have cf : Continuous F:=by unfold F; fun_prop
  have inc (t : I) : StrictMono (fun v=> F (t,v)):=by
    intro x y xy
    dsimp [F]
    have l:=ma false xy
    have r:=ma true xy
    rcases eq_or_lt_of_le t.property.1 with hz|pp
    · simp [←hz,l]
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left l.le (sub_nonneg.mpr t.property.2)) (mul_lt_mul_of_pos_left r pp)
  let φ : C(I×ℝ,I×ℝ):=⟨_,continuous_fst.prodMk cf⟩
  let K : Ribbon P:={chart:=J.chart.comp φ,embed:=J.embed.comp (triangular F cf inc),ends:=fun t v=>J.ends t (F (t,v))}
  refine ⟨K,fun t=>congrArg J.chart (Prod.ext rfl (by simp [φ,F,za])),?_⟩
  intro b v
  have e:=transition_eq E J b (sm b v)
  apply Subtype.ext
  change J.chart (endTime b,F (endTime b,v))=_
  have val : F (endTime b,v)=a b v:=by cases b <;> simp [F,endTime]
  rw [val]
  exact congrArg Subtype.val e

theorem align (E : EndCharts P) (J K : Ribbon P) (hj : PositiveEnds E J) (hk : PositiveEnds E K) :
    ∃ J' K' : Ribbon P,(∀t : I,J'.chart (t,0)=J.chart (t,0)) ∧
      (∀t : I,K'.chart (t,0)=K.chart (t,0)) ∧ J'.SameEnds K' := by
  obtain ⟨a,pa,fa⟩:=fit hj
  obtain ⟨b,pb,fb⟩:=fit hk
  let d:=min a b
  have pd : 0<d:=lt_min pa pb
  have sa:=Metric.ball_subset_ball (x:=(0:ℝ)) (min_le_left a b)
  have sb:=Metric.ball_subset_ball (x:=(0:ℝ)) (min_le_right a b)
  obtain ⟨J',jc,je⟩:=shrink J hj pd (fun k=>⟨sa.trans (fa k).1,(fa k).2.mono sa⟩)
  obtain ⟨K',kc,ke⟩:=shrink K hk pd (fun k=>⟨sb.trans (fb k).1,(fb k).2.mono sb⟩)
  refine ⟨J',K',jc,kc,?_⟩
  rintro t (rfl|rfl) w
  · exact congrArg Subtype.val ((je false w).trans (ke false w).symm)
  · exact congrArg Subtype.val ((je true w).trans (ke true w).symm)

open Seed Seed.ProductMarking Seed.PageBoundary Seed.BoundaryCircles Rim.History.SpanningArc
open private Ribbon.old Ribbon.banks from VIIISpanningCut

/-- Ordinary collared proper arcs with the orientation at the two ends
measured in boundary coordinates. A separate chart is allowed for every
arc. No parametrizations or common widths are prescribed on its ends. -/
def OrientedRibbons : Prop :=
  ∀ (r : ℕ) (x y : CircuitIndex.Color (2*r+1) × Clock),x.1≠y.1 →
    ∃ E : EndCharts (perimeter (2*r+1)),∀ a : Path (point r x) (point r y),
      IsEmbedding a → Proper a → ∃ J : Ribbon (perimeter (2*r+1)),
        (∀ t : I,J.chart (t,0)=a t) ∧ PositiveEnds E J

theorem transitivity (ribbons : OrientedRibbons) (classify : SlitClassification) : Rim.History.SpanningArc.Transitivity := by
  intro r x y ne a b ea eb pa pb
  let :=PerimeterArcs.page_t2 (2*r+1)
  obtain ⟨E,charts⟩:=ribbons r x y ne
  obtain ⟨U,ua,hu⟩:=charts a ea pa
  obtain ⟨V,vb,hv⟩:=charts b eb pb
  obtain ⟨J,K,js,ks,same⟩:=align E U V hu hv
  have ja (t : I) : J.chart (t,0)=a t:=(js t).trans (ua t)
  have kb (t : I) : K.chart (t,0)=b t:=(ks t).trans (vb t)
  have closed : IsClosed (perimeter (2*r+1)) := by
    have eqn : perimeter (2*r+1)=range (fun p : (perimeter (2*r+1))=>p.val):=Subtype.range_coe.symm
    rw [eqn]
    have compact : CompactSpace (perimeter (2*r+1)):=(BoundaryCircles.equivalence (2*r+1) (by omega)).symm.compactSpace
    exact isCompact_range continuous_subtype_val |>.isClosed
  obtain ⟨H,hl,hb⟩:=J.boundary_homeo K closed same
  obtain ⟨G,ext⟩:=classify r J K ⟨x,y,ne,(ja 0).trans a.source,(ja 1).trans a.target⟩
    ⟨x,y,ne,(kb 0).trans b.source,(kb 1).trans b.target⟩ H
  obtain ⟨F,fix,core⟩:=J.reglue K same G
    (fun z=>(congrArg Subtype.val (ext (Ribbon.old J z))).trans (hl z))
    (fun c t=>(ext (Ribbon.banks J (c,t))).trans (congrArg Subtype.val (hb (c,t))))
  refine ⟨F,fix,?_⟩
  rw [←range_comp]
  exact congrArg range (funext fun t=>(congrArg F (ja t).symm).trans ((core t).trans (kb t)))

end EmbeddedSurfaces.Geometry.SurfaceSlit.Relative
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Relative.align

#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Relative.transitivity
