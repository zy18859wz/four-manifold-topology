import IXSurfaceSlitCircle
import CompactCutSurface

/-! Explicit open quadrants and their half-plane charts at a slit rectangle.
The corner is flattened by subtracting the two nonnegative coordinates,
retaining their minimum as the inward coordinate. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
namespace EmbeddedSurfaces.Geometry.SurfaceSlit.Corners
open private Relative.endTime from VIIIRelativeSurface
open private Ribbon.side Ribbon.edge Ribbon.chart_mem from VIIISpanningCut
abbrev Ray := Rim.History.ArcMarked.CutSurface.Ray
private def zero : Ray:=⟨0,by norm_num⟩
private def v (b : Bool) (s : Ray) : ℝ:=if b then 1+s.val else -(1+s.val)
private theorem v_emb (b : Bool) : IsEmbedding (v b) := by
  have h:=(Homeomorph.addLeft (1:ℝ)).isEmbedding.comp (IsEmbedding.subtypeVal (p:=fun x : ℝ=>x∈Ici 0))
  cases b
  · exact (Homeomorph.neg ℝ).isEmbedding.comp h
  · exact h
variable {X : Type} [TopologicalSpace X] {P : Set X} (J : Ribbon P)
private theorem inside (b : Bool) (t : I) (s : Ray) : J.chart (t,v b s)∈J.cut := by
  rw [Ribbon.chart_mem]; have nn : 0≤s.val:=s.property
  cases b <;> simp only [v,Bool.false_eq_true,ite_false,ite_true,mem_Ioo] <;> rintro ⟨lo,hi⟩ <;> linarith

def bank (b : Bool) : C(I×Ray,J.cut) :=
  ⟨fun p=>⟨_,inside J b p.1 p.2⟩,
    (J.chart.continuous.comp (continuous_fst.prodMk ((v_emb b).continuous.comp continuous_snd))).subtype_mk _⟩

theorem bank_open (b : Bool) : IsOpenEmbedding (bank J b) := by
  have emb : IsEmbedding (bank J b):=(J.embed.isEmbedding.comp ((IsEmbedding.id (X:=I)).prodMap (v_emb b))).codRestrict _ _
  let half : Set (I×ℝ):=if b then {p|0<p.2} else {p|p.2<0}
  have op : IsOpen half:=by cases b; exact isOpen_lt continuous_snd continuous_const; exact isOpen_lt continuous_const continuous_snd
  have R : range (bank J b)=Subtype.val ⁻¹' (J.chart '' half):=by
    ext x; constructor
    · rintro ⟨⟨t,⟨s,hs⟩⟩,rfl⟩; refine ⟨(t,v b ⟨s,hs⟩),?_,rfl⟩
      change 0≤s at hs; cases b
      · change -(1+s)<0; linarith
      · change 0<1+s; linarith
    · rintro ⟨⟨t,y⟩,hy,e⟩
      have out:=(Ribbon.chart_mem J t y).mp (e ▸ x.property)
      cases b
      · change y<0 at hy
        have le:y≤ -1:=le_of_not_gt fun h=>out ⟨h,by linarith⟩
        let s:Ray:=⟨-y-1,by change 0≤ -y-1;linarith⟩
        have vs : v false s=y:=by simp [v,s]
        exact ⟨(t,s),Subtype.ext ((congrArg (fun z=>J.chart (t,z)) vs).trans e)⟩
      · change 0<y at hy
        have ge:1≤y:=le_of_not_gt fun h=>out ⟨by linarith,h⟩
        let s:Ray:=⟨y-1,by change 0≤y-1;linarith⟩
        have vs : v true s=y:=by simp [v,s]
        exact ⟨(t,s),Subtype.ext ((congrArg (fun z=>J.chart (t,z)) vs).trans e)⟩
  exact ⟨emb,R ▸ (J.embed.isOpenMap _ op).preimage continuous_subtype_val⟩

/-- The two physical types of boundary pieces meet in the coordinate axes. -/
theorem bank_boundary (b : Bool) (t : I) (s : Ray) :
    bank J b (t,s)∈J.boundary ↔ (t=0 ∨ t=1) ∨ s.val=0 := by
  obtain ⟨s,hs⟩:=s; change (0:ℝ)≤s at hs
  constructor
  · rintro (h|⟨c,u,e⟩)
    · exact Or.inl ((J.ends ..).mp h)
    · have eqn : Ribbon.side c=v b ⟨s,hs⟩:=congrArg Prod.snd (J.embed.injective (congrArg Subtype.val e))
      right; change s=0; cases c <;> cases b <;> simp only [Ribbon.side,v,Bool.false_eq_true,ite_false,ite_true] at eqn <;> linarith
  · rintro (h|h)
    · exact Or.inl ((J.ends ..).mpr h)
    · refine Or.inr ⟨b,t,Subtype.ext (congrArg (fun a=>J.chart (t,a)) ?_)⟩
      change s=0 at h; cases b <;> simp only [Ribbon.side,v,Bool.false_eq_true,ite_false,ite_true,h,add_zero]

private def flatten : (Ray×Ray) ≃ₜ (ℝ×Ray) where
  toFun (p : Ray×Ray):=(p.1.val-p.2.val,⟨min p.1.val p.2.val,(show (0:ℝ)≤min p.1.val p.2.val from le_min p.1.property p.2.property)⟩)
  invFun (p : ℝ×Ray):=(⟨max p.1 0+p.2.val,(show (0:ℝ)≤ max p.1 0 + p.2.val from add_nonneg (le_max_right p.1 0) p.2.property)⟩,
    ⟨max (-p.1) 0+p.2.val,(show (0:ℝ)≤ max (-p.1) 0 + p.2.val from add_nonneg (le_max_right (-p.1) 0) p.2.property)⟩)
  left_inv:=by
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    apply Prod.ext
    · apply Subtype.ext; change max (x-y) 0 + min x y=x
      cases le_total x y with
      | inl h=>rw [min_eq_left h,max_eq_right (by linarith)];ring
      | inr h=>rw [min_eq_right h,max_eq_left (by linarith)];ring
    · apply Subtype.ext; change max (-(x-y)) 0 + min x y=y
      cases le_total x y with
      | inl h=>rw [min_eq_left h,max_eq_left (by linarith)];ring
      | inr h=>rw [min_eq_right h,max_eq_right (by linarith)];ring
  right_inv:=by
    rintro ⟨x,y⟩; rcases le_total x 0 with h|h
    · apply Prod.ext
      · change max x 0+_-(max (-x) 0+_)=x; rw [max_eq_right h,max_eq_left (by linarith)]; ring
      · apply Subtype.ext; change min (max x 0+_) (max (-x) 0+_)=_
        rw [max_eq_right h,max_eq_left (by linarith),min_eq_left (by linarith)]; ring
    · apply Prod.ext
      · change max x 0+_-(max (-x) 0+_)=x; rw [max_eq_left h,max_eq_right (by linarith)]; ring
      · apply Subtype.ext; change min (max x 0+_) (max (-x) 0+_)=_
        rw [max_eq_left h,max_eq_right (by linarith),min_eq_right (by linarith)]; ring
  continuous_toFun:=by apply Continuous.prodMk; fun_prop; apply Continuous.subtype_mk;fun_prop
  continuous_invFun:=by apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop

private abbrev Tip := {x : Ray // x.val<1}
private def includeTip : Tip → I := fun x=>⟨x.val.val,x.val.property,x.property.le⟩
private theorem tip_open : IsOpenEmbedding includeTip := by
  have emb : IsEmbedding includeTip := IsEmbedding.subtypeVal.of_comp_iff.mp ((IsEmbedding.subtypeVal (p:=fun x:ℝ=>x∈Ici 0)).comp (IsEmbedding.subtypeVal (p:=fun x:Ray=>x.val<1)))
  have h : range includeTip = Iio (1:I) := by
    ext x; constructor
    · rintro ⟨q,rfl⟩; exact q.property
    · intro hx; exact ⟨⟨⟨x.val,x.property.1⟩,hx⟩,Subtype.ext rfl⟩
  exact ⟨emb,h ▸ isOpen_Iio⟩

private def flip (k : Bool) : I ≃ₜ I := if k then unitInterval.symmHomeomorph else .refl _
private def cornerPoint : Tip×Ray := (⟨zero,by change (0:ℝ)<1; norm_num⟩,zero)

private def chartAxes : ℝ×Ray ≃ₜ Euclid 1×Ray :=
  ((ContinuousLinearEquiv.ofFinrankEq (by simp) : ℝ ≃L[ℝ] Euclid 1).toHomeomorph).prodCongr (.refl _)

/-- The physical corner at each labelled end and long side admits a
centered half-plane chart for the actual subspace topology of the slit. -/
theorem corner_chart (b k : Bool) :
    ∃ c : OpenPartialHomeomorph J.cut (Euclid 1 × Ray),
      Ribbon.edge J b (Relative.endTime k)∈c.source ∧
      (c (Ribbon.edge J b (Relative.endTime k))).2.val=0 := by
  let _ : Nonempty (Tip×Ray):=⟨cornerPoint⟩
  let f := (bank J b) ∘ Prod.map ((flip k) ∘ includeTip) id
  have fe : IsOpenEmbedding f:=(bank_open J b).comp (((flip k).isOpenEmbedding.comp tip_open).prodMap IsOpenEmbedding.id)
  let g := chartAxes ∘ flatten ∘ Prod.map ((↑) : Tip→Ray) id
  have ge : IsOpenEmbedding g:=chartAxes.isOpenEmbedding.comp (flatten.isOpenEmbedding.comp
    (((isOpen_lt continuous_subtype_val continuous_const).isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id))
  let F:=fe.toOpenPartialHomeomorph f
  let G:=ge.toOpenPartialHomeomorph g
  have start : f cornerPoint=Ribbon.edge J b (Relative.endTime k):=by
    apply Subtype.ext; change J.chart ((flip k) (includeTip cornerPoint.1),v b cornerPoint.2)=_
    have fc : (flip k) (includeTip cornerPoint.1)=Relative.endTime k:=by cases k <;> apply Subtype.ext <;> norm_num [flip,includeTip,cornerPoint,zero,Relative.endTime,unitInterval.symmHomeomorph] <;> rfl
    have vc : v b cornerPoint.2=Ribbon.side b:=by cases b <;> norm_num [v,cornerPoint,zero,Ribbon.side] <;> rfl
    rw [fc,vc];rfl
  have hf : cornerPoint∈F.source:=mem_univ _
  have inv : F.symm (Ribbon.edge J b (Relative.endTime k))=cornerPoint:=start ▸ F.left_inv hf
  refine ⟨F.symm.trans G,⟨start ▸ F.map_source hf,?_⟩,?_⟩
  · exact mem_univ _
  · change (g (F.symm _)).2.val=0; rw [inv];simp [g,chartAxes,flatten,cornerPoint,zero]; rfl

end EmbeddedSurfaces.Geometry.SurfaceSlit.Corners
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Corners.bank_open
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Corners.bank_boundary
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Corners.corner_chart
