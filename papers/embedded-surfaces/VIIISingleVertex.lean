import VIIISurfaceInputs
import ArcMarkedParallelClass
import Batteries.Tactic.OpenPrivate

/-! A one-sided isolated contact of two Jordan curves is removable by an
explicit ambient isotopy supported in the given chart. Only the local
four-branch position theorem is needed to use the ordinary twist formula
for a dual, without comparing all finite intersection numbers. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace EmbeddedSurfaces.Geometry.SurfaceIntersection
open Labels Seed Seed.EnlargedFaces
variable {S : ClosedOriented 2}
open private shift width tent shift_off shift_bij from ArcMarkedParallelClass

private def depth (y : ℝ) := -(max 0 (1-|y|))
private def shear (t : I) (z : Plane) : Plane := (shift (depth z.2) t z.1,z.2)
private theorem shear_cont : Continuous (fun z : I×Plane=>shear z.1 z.2) := by unfold shear shift depth width tent; fun_prop (disch := intro x; positivity)
private theorem shear_bij (t : I) : Bijective (shear t) := by
  constructor
  · rintro ⟨x,y⟩ ⟨x',y'⟩ eqn
    obtain rfl : y=y':=congrArg Prod.snd eqn
    exact Prod.ext ((shift_bij (depth y) t).injective (congrArg Prod.fst eqn)) rfl
  · rintro ⟨x,y⟩; obtain ⟨u,hu⟩:=(shift_bij (depth y) t).surjective x
    exact ⟨(u,y),Prod.ext hu rfl⟩
private theorem shear_off (t : I) (z : Plane) (h : z∉Icc (-2:ℝ) 2 ×ˢ Icc (-1:ℝ) 1) : shear t z=z := by
  have bound : |depth z.2|≤1 := by simp [depth,max_le_iff,abs_of_nonneg,abs_nonneg]
  refine Prod.ext ?_ rfl
  by_cases hy : z.2∈Icc (-1:ℝ) 1
  · apply shift_off
    have hz : ¬ |z.1|≤2:=fun bad=>h ⟨abs_le.mp bad,hy⟩
    unfold width; linarith [lt_of_not_ge hz]
  · have big : 1≤|z.2|:=(lt_of_not_ge (fun small=>hy (abs_le.mp small))).le
    simp [shear,depth,max_eq_left (sub_nonpos.mpr big),shift]
private theorem shear_axis (y : ℝ) : shear 1 (0,y)=(depth y,y) := by
  have pos : 0<width (depth y):=by unfold width; positivity
  refine Prod.ext ?_ rfl
  change shift (depth y) 1 0=_
  simp [shift,tent,max_eq_right pos.le,pos.ne']

variable (j : C(Plane,S.carrier)) (emb : IsOpenEmbedding j)
private abbrev co := (emb.toOpenPartialHomeomorph j).symm
private def deform (t : I) (x : S.carrier) : S.carrier :=
  if x∈range j then j (shear t (co j emb x)) else x
private theorem deform_on (t : I) (z : Plane) : deform j emb t (j z)=j (shear t z) := by
  simp [deform,co,emb.toOpenPartialHomeomorph_left_inv j]
private theorem deform_bij (t : I) : Bijective (deform j emb t) := by
  constructor
  · intro x y eqn
    by_cases hx : x∈range j <;> by_cases hy : y∈range j
    · obtain ⟨u,rfl⟩:=hx; obtain ⟨v,rfl⟩:=hy; rw [deform_on,deform_on] at eqn
      exact congrArg j ((shear_bij t).injective (emb.injective eqn))
    · obtain ⟨u,rfl⟩:=hx; rw [deform_on,show deform j emb t y=y from ite_eq_right hy] at eqn
      exact (hy ⟨_,eqn⟩).elim
    · obtain ⟨v,rfl⟩:=hy; rw [deform_on,show deform j emb t x=x from ite_eq_right hx] at eqn
      exact (hx ⟨_,eqn.symm⟩).elim
    · simpa [deform,hx,hy] using eqn
  · intro x
    by_cases hx : x∈range j
    · obtain ⟨v,rfl⟩:=hx; obtain ⟨u,rfl⟩:=(shear_bij t).surjective v
      exact ⟨j u,deform_on ..⟩
    · exact ⟨x,ite_eq_right hx⟩

private theorem deform_cont : Continuous (fun w : I×S.carrier=>deform j emb w.1 w.2) := by
  let K:=j '' (Icc (-2:ℝ) 2 ×ˢ Icc (-1:ℝ) 1)
  have kc : IsCompact K:=(isCompact_Icc.prod isCompact_Icc).image j.continuous
  have off (t : I) (x : S.carrier) (hx : x∉K) : deform j emb t x=x := by
    by_cases inside : x∈range j
    · obtain ⟨z,rfl⟩:=inside
      rw [deform_on,shear_off _ _ (fun h=>hx ⟨_,h,rfl⟩)]
    · exact ite_eq_right inside
  apply continuous_iff_continuousAt.mpr; intro w
  by_cases hn : w.2∈range j
  · have hc := ((co j emb).continuousAt (by simpa [co] using hn)).comp (continuous_snd.continuousAt (x:=w))
    apply (j.continuous.continuousAt.comp (shear_cont.continuousAt.comp (continuous_fst.continuousAt.prodMk hc))).congr_of_eventuallyEq
    filter_upwards [(emb.isOpen_range.preimage continuous_snd).mem_nhds (x:=w) hn] with q hq using ite_eq_left hq
  · have out : w.2∉K:=fun ⟨z,_,e⟩=>hn ⟨z,e⟩
    apply continuous_snd.continuousAt.congr_of_eventuallyEq
    filter_upwards [(kc.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds (x:=w) out] with q hq using off _ _ hq

private theorem isotopy : ∃ h∈isotopicToOne (positive S),∀ x,h.val x=deform j emb 1 x := by
  let f (p : I×S.carrier):=(p.1,deform j emb p.1 p.2)
  have bij : Bijective f := by
    constructor
    · rintro ⟨t,x⟩ ⟨s,y⟩ eqn
      obtain rfl : t=s:=congrArg Prod.fst eqn
      exact Prod.ext rfl ((deform_bij j emb t).injective (congrArg Prod.snd eqn))
    · rintro ⟨t,w⟩; obtain ⟨v,hv⟩:=(deform_bij j emb t).surjective w
      exact ⟨(t,v),Prod.ext rfl hv⟩
  let E:=Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f bij) (continuous_fst.prodMk (deform_cont j emb))
  let F (t : I):=Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective _ (deform_bij j emb t)) ((deform_cont j emb).comp (continuous_const.prodMk continuous_id))
  have inv (t:I) (x:S.carrier) : (F t).symm x=(E.symm (t,x)).2 := by
    have e:=E.apply_symm_apply (t,x)
    have ht : (E.symm (t,x)).1=t:=congrArg Prod.fst e
    have hx : deform j emb (E.symm (t,x)).1 (E.symm (t,x)).2=x:=congrArg Prod.snd e
    rw [ht] at hx
    exact (F t).symm_apply_eq.mpr hx.symm
  let A : Family (⊤ : Subgroup (S.carrier ≃ₜ S.carrier)) := {
    atTime t:=⟨F t,Subgroup.mem_top _⟩
    forward:=deform_cont j emb
    backward:=by change Continuous (fun p : I×S.carrier=>(F p.1).symm p.2); simp_rw [inv]; exact continuous_snd.comp E.symm.continuous }
  have st : (A.atTime 0).val=1:=by
    ext p; change deform j emb 0 p=p
    by_cases hp : p∈range j
    · obtain ⟨u,rfl⟩:=hp; rw [deform_on]; simp [shear,shift]
    · exact ite_eq_right hp
  let B : Family (positive S):=⟨fun t=>⟨_,preserves_slice A st t⟩,A.forward,A.backward⟩
  exact ⟨B.atTime 1,⟨B,Subtype.ext st,rfl⟩,fun _=>rfl⟩

include emb in
theorem remove_contact (a b : CircleImage S) (x : S.carrier) (single : a.val∩b.val={x})
    (center : j 0=x) (axis : ∀ z,j z∈a.val ↔ z.1=0) (half : ∀ z,j z∈b.val → 0≤z.1) :
    MeetIn S (curveClass S a) (curveClass S b) 0 := by
  obtain ⟨h,iso,changeAt⟩:=isotopy j emb
  have imageClass : curveClass S (move S h a)=curveClass S a:=(Quotient.sound (s:=circleSetoid S) (a:=a) (b:=move S h a) ⟨h,iso,rfl⟩).symm
  have empty : (move S h a).val∩b.val=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro p ⟨⟨q,hq,rfl⟩,hb⟩
    rw [changeAt q] at hb
    by_cases inside : q∈range j
    · obtain ⟨⟨w,y⟩,rfl⟩:=inside
      obtain rfl : w=0:=(axis (w,y)).mp hq
      rw [deform_on,shear_axis] at hb
      have n:=half (depth y,y) hb
      have hy : depth y=0:=le_antisymm (neg_nonpos.mpr (le_max_left ..)) n
      rw [hy] at hb
      have iden : j (0,y)=x:=by change j (0,y)∈({x}:Set _); rw [←single]; exact ⟨hq,hb⟩
      have zero : y=0:=congrArg (fun v:Plane=>v.2) (emb.injective (iden.trans center.symm))
      norm_num [zero,depth] at hy
    · rw [show deform j emb 1 q=q from ite_eq_right inside] at hb
      have iden : q=x:=by change q∈({x}:Set _); rw [←single]; exact ⟨hq,hb⟩
      exact inside ⟨0,center.trans iden.symm⟩
  exact ⟨_,b,imageClass,rfl,empty ▸ finite_empty,by rw [empty,ncard_empty]⟩

/-- The local Jordan-star theorem at a single vertex of a two-circle graph:
alternating ends form crossing axes; otherwise the first strand is the
vertical axis and the second is on one closed side in a plane chart. -/
def VertexCharts (S : ClosedOriented 2) : Prop :=
  ∀ a b : CircleImage S,∀ x,a.val∩b.val={x} → CrossingCharts a b ∨
    ∃ j : C(Plane,S.carrier), IsOpenEmbedding j ∧ j 0=x ∧
      (∀ z,j z∈a.val ↔ z.1=0) ∧ ∀ z,j z∈b.val → 0≤z.1

theorem dual_minimum (charts : VertexCharts S) {a b : CurveClass S} (m : MeetOnce S a b) :
    TransverseMin S a b 1 := by
  obtain ⟨⟨c,d,hc,hd,fin,count⟩,cannot⟩:=m
  obtain ⟨x,hx⟩:=ncard_eq_one.mp count
  rcases charts c d x hx with crossed|⟨f,em,center,ax,half⟩
  · refine ⟨⟨c,d,hc,hd,crossed,fin,count⟩,?_⟩
    intro n w
    exact Nat.pos_of_ne_zero (fun hz=>cannot (hz ▸ transverse_meet w))
  · exact False.elim (cannot (hc ▸ hd ▸ remove_contact f em c d x hx center ax half))

def vertexTwists (charts : VertexCharts S) (laws : DehnLaws S) : TwistAction S where
  twist:=laws.twist
  fixes:=laws.fixes
  natural:=laws.natural
  dualOrbit {c d} h:=by
    have grows (n : ℕ) : TransverseMin S d (laws.twist c ^ n • d) n:=by simpa using laws.power (dual_minimum charts h) n
    intro m n same
    change laws.twist c ^ m • d=laws.twist c ^ n • d at same
    have u:=grows m
    rw [same] at u
    exact le_antisymm (u.2 n (grows n).1) ((grows n).2 m u.1)

end EmbeddedSurfaces.Geometry.SurfaceIntersection
#print axioms EmbeddedSurfaces.Geometry.SurfaceIntersection.remove_contact
#print axioms EmbeddedSurfaces.Geometry.SurfaceIntersection.dual_minimum
#print axioms EmbeddedSurfaces.Geometry.SurfaceIntersection.vertexTwists
