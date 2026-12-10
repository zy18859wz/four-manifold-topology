import IXSurfaceSlitCorners
import IXBordered

/-! Plane charts off the removed rectangle, inherited old boundary charts,
and new half-plane charts along its two long sides. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace EmbeddedSurfaces.Geometry.SurfaceSlit.Atlas
open Corners
open private Ribbon.side Ribbon.edge Ribbon.chart_mem Ribbon.bank_or_edge Ribbon.Width Ribbon.band from VIIISpanningCut
open private Corners.Tip Corners.includeTip Corners.tip_open Corners.flatten Corners.chartAxes Corners.zero Corners.v from IXSurfaceSlitCorners
open private Relative.endTime from VIIIRelativeSurface
variable {X : Type} [TopologicalSpace X] {P : Set X} (J : Ribbon P)

theorem side_chart (b : Bool) (t : I) : ∃ c : OpenPartialHomeomorph J.cut (Euclid 1 × Ray),
    Ribbon.edge J b t∈c.source ∧ (c (Ribbon.edge J b t)).2.val=0 := by
  by_cases eqn : t=1
  · subst t;exact corner_chart J b true
  let q : Corners.Tip×Ray := (⟨⟨t.val,t.property.1⟩,lt_of_le_of_ne t.property.2 (fun h=>eqn (Subtype.ext h))⟩,Corners.zero)
  let _ : Nonempty (Corners.Tip×Ray):=⟨q⟩
  let f := (bank J b) ∘ Prod.map Corners.includeTip id
  have fe : IsOpenEmbedding f:=(bank_open J b).comp (Corners.tip_open.prodMap IsOpenEmbedding.id)
  let g := Corners.chartAxes ∘ Corners.flatten ∘ Prod.map ((↑) : Corners.Tip→Ray) id
  have ge : IsOpenEmbedding g:=Corners.chartAxes.isOpenEmbedding.comp (Corners.flatten.isOpenEmbedding.comp
    (((isOpen_lt continuous_subtype_val continuous_const).isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id))
  let F:=fe.toOpenPartialHomeomorph f
  let G:=ge.toOpenPartialHomeomorph g
  have start : f q=Ribbon.edge J b t:=by
    apply Subtype.ext; apply congrArg (fun a=>J.chart (t,a)); cases b <;> change (if _ then 1+(0:ℝ) else -(1+0))=_ <;> norm_num [Ribbon.side]
  have hf : q∈F.source:=mem_univ _
  have inv : F.symm (Ribbon.edge J b t)=q:=start ▸ F.left_inv hf
  refine ⟨F.symm.trans G,⟨start ▸ F.map_source hf,mem_univ _⟩,?_⟩
  change (g (F.symm _)).2.val=0; rw [inv]
  change min t.val 0=0; exact min_eq_right t.property.1

variable [T2Space X]
private def Outside := (range (Ribbon.band J))ᶜ
private theorem outside_open : IsOpen (Outside J) :=
  (isCompact_range (Ribbon.band J).continuous).isClosed.isOpen_compl
private theorem outside_in : Outside J ⊆ J.cut := by
  rintro x h ⟨⟨t,v⟩,⟨_,lo,hi⟩,e⟩
  exact h ⟨(t,⟨v,lo.le,hi.le⟩),e⟩

private theorem boundary_iff (x : J.cut) : x∉J.boundary ↔ x.val∉P ∧ x.val∈Outside J := by
  constructor
  · intro h; refine ⟨fun hx=>h (Or.inl hx),?_⟩
    rintro ⟨v,hv⟩; obtain ⟨b,_,eqn⟩:=Ribbon.bank_or_edge J x v hv.symm
    exact h (Or.inr ⟨b,_,eqn.symm⟩)
  · rintro ⟨hp,out⟩ (inP|⟨b,t,h⟩)
    · exact hp inP
    · apply out; refine ⟨(t,⟨Ribbon.side b,?_⟩),congrArg Subtype.val h⟩
      cases b <;> norm_num [Ribbon.side]

private def enter : C(Outside J,J.cut):=⟨fun x=>⟨x.val,outside_in J x.property⟩,continuous_subtype_val.subtype_mk _⟩
private theorem enter_open : IsOpenEmbedding (enter J) := by
  have e : IsEmbedding (enter J):=IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have im : range (enter J)=Subtype.val ⁻¹' Outside J:=by
    ext x; constructor; rintro ⟨u,rfl⟩;exact u.property
    intro h; exact ⟨⟨x.val,h⟩,Subtype.ext rfl⟩
  exact ⟨e,im ▸ (outside_open J).preimage continuous_subtype_val⟩

private theorem inherit {Y:Type} [TopologicalSpace Y] (x:J.cut) (h:x.val∈Outside J)
    (c:OpenPartialHomeomorph X Y) (atx:x.val∈c.source):
    ∃ e : OpenPartialHomeomorph J.cut Y,x∈e.source ∧ e x=c x.val := by
  let q : Outside J:=⟨x.val,h⟩
  let _:Nonempty (Outside J):=⟨q⟩
  let a:=(enter_open J).toOpenPartialHomeomorph (enter J)
  let b:=(outside_open J).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph ((↑):Outside J→X)
  have start:a q=x:=Subtype.ext rfl
  have ha:q∈a.source:=mem_univ _
  have mark:a.symm x=q:=start ▸ a.left_inv ha
  refine ⟨a.symm.trans (b.trans c),⟨start ▸ a.map_source ha,?_⟩,?_⟩
  · change a.symm x∈(b.trans c).source; rw [mark]; exact ⟨mem_univ _,atx⟩
  · change c (b (a.symm x))=c x.val; rw [mark];rfl

theorem plane (old : ∀ x : ↥Pᶜ, ∃ c : OpenPartialHomeomorph X (Euclid 2),x.val∈c.source)
    (x : ↥J.boundaryᶜ) : ∃ c : OpenPartialHomeomorph J.cut (Euclid 2),x.val∈c.source := by
  obtain ⟨hp,out⟩:=(boundary_iff J x.val).mp x.property
  obtain ⟨c,hc⟩:=old ⟨x.val.val,hp⟩
  obtain ⟨e,he,_⟩:=inherit J x.val out c hc; exact ⟨e,he⟩

theorem half (old : ∀ x : P,∃ c : OpenPartialHomeomorph X (Euclid 1×Ray),
    x.val∈c.source ∧ (c x.val).2.val=0) (x : J.boundary) :
    ∃ c : OpenPartialHomeomorph J.cut (Euclid 1×Ray),x.val∈c.source ∧ (c x.val).2.val=0 := by
  by_cases out:x.val.val∈Outside J
  · have hp:x.val.val∈P:=by
      by_contra no; exact ((boundary_iff J x.val).mpr ⟨no,out⟩) x.property
    obtain ⟨c,here,hc⟩:=old ⟨_,hp⟩
    obtain ⟨e,he,ev⟩:=inherit J x.val out c here;exact ⟨e,he,ev ▸ hc⟩
  · obtain ⟨v,hv⟩:=show x.val.val∈range (Ribbon.band J) from Classical.not_not.mp out
    obtain ⟨b,_,eqn⟩:=Ribbon.bank_or_edge J x.val v hv.symm
    rw [eqn];exact side_chart J b v.1

def interiorMap : C(↥J.boundaryᶜ,↥Pᶜ) :=
  ⟨fun x=>⟨x.val.val,((boundary_iff J x.val).mp x.property).1⟩,continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _⟩
theorem interior_open : IsOpenEmbedding (interiorMap J) := by
  have emb : IsEmbedding (interiorMap J):=by
    apply (IsEmbedding.subtypeVal (p:=fun q:X=>q∈Pᶜ)).of_comp_iff.mp
    change IsEmbedding (((↑):J.cut→X) ∘ ((↑):↥J.boundaryᶜ→J.cut))
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have rangeI : range (interiorMap J)=Subtype.val ⁻¹' Outside J:=by
    ext x;constructor
    · rintro ⟨q,rfl⟩;exact ((boundary_iff J q.val).mp q.property).2
    · intro hx
      let q : J.cut:=⟨x.val,outside_in J hx⟩
      exact ⟨⟨q,(boundary_iff J q).mpr ⟨x.property,hx⟩⟩,Subtype.ext rfl⟩
  exact ⟨emb,rangeI ▸ (outside_open J).preimage continuous_subtype_val⟩
end EmbeddedSurfaces.Geometry.SurfaceSlit.Atlas
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Atlas.side_chart
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Atlas.plane
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Atlas.half
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Atlas.interior_open
