import IXArcPlacement

/-! Simultaneous signed matching of strips at arbitrary points on different
perimeter circles of the polynomial page. -/
noncomputable section
open Set Function Topology ContinuousMap Filter
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace EmbeddedSurfaces.Geometry.PhaseIX.Bordered.FreeEnds
open Rim Rim.History ArcMarked Seed ProductMarking PageBoundary SurfaceBanks SurfaceSlit
open private Relative.endTime from VIIIRelativeSurface
open private SurfaceBanks.parametrization SurfaceBanks.parametrization_apply SurfaceBanks.degree_congr from VIIIBoundaryClassification
open private canonical isoDegree dir_degree from VIIIBoundaryInterpolation
open private Arc.marked_component from IXPositiveStrip
open private Connectivity.sameSide from IXSurfaceSlitBoundary
variable {r : ℕ}
abbrev label (J : Arc.Strip r) := Matching.label J (Arc.coords r)
abbrev Center (J K : Arc.Strip r) := ∀ b,Relative.trace J b 0=Relative.trace K b 0

theorem read (J : Arc.Strip r) (b : Bool) (s : ℝ) :
    model r (label J b) (Arc.Coordinates J b s)=J.chart (Relative.endTime b,s) := by
  let z:=Relative.trace J b s
  have e : (label J b,Arc.Coordinates J b s)=Arc.coords r z:=Prod.ext (Connectivity.sameSide J (Arc.coords r) b s).symm rfl
  exact (Reflection.bankParam_val ..).symm.trans ((congrArg (fun v=>(Reflection.bankParam r v).val) e).trans
    (congrArg Subtype.val ((Reflection.bankParam r).apply_symm_apply z)))

private theorem motion (normal : NormalForms) (ext : BoundaryTheorem) (J K : Arc.Strip r) (c : Center J K)
    (dj : Matching.Distinct J (Arc.coords r)) (dk : Matching.Distinct K (Arc.coords r))
    (oj : Ordinary J.boundary) (ok : Ordinary K.boundary)
    (Q : C(Page (2*r+1),Circle)) (qh : ∀ b (v : Circle≃ₜCircle), signedDegree ((Q.comp (model r b)).comp (v:C(_,_)))=signedDegree (v:C(_,_))) :
    ∃ v : Bool→Circle≃ₜCircle, signedDegree (v false:C(_,_))=signedDegree (v true:C(_,_)) ∧
      ∀ b s,s∈Icc (-1:ℝ) 1 → v b (Arc.Coordinates J b s)=Arc.Coordinates K b s := by
  let old := CutSurface.model_page r
  let := old.1
  let := old.2.1
  let := old.2.2.1
  have lab (b : Bool) : label J b=label K b:=congrArg (fun z=>(Arc.coords r z).1) (c b)
  obtain ⟨H,along,sets⟩:=Matching.bands J (Arc.coords r) K dj dk
    (Characters.match_cuts normal ext J K (Arc.coords r) dj dk oj ok)
  let p (b : Bool):=model r (label J b)
  let a (b : Bool):=(H:C(Page (2*r+1),Page (2*r+1))).comp (p b)
  have im (b : Bool) : range (a b)=range (p b) := by
    change range (H ∘ p b)=_
    rw [range_comp]
    simpa only [← show label J b=label K b from lab b,Arc.marked_component] using sets b
  let v (b : Bool):=SurfaceBanks.parametrization (a b) (p b) (H.isEmbedding.comp (model_embedded r _))
    (model_embedded r _) (im b)
  have act (b : Bool) (z : Circle) : H (p b z)=p b (v b z):=(SurfaceBanks.parametrization_apply (a b) (p b) _ _ (im b) z).symm
  let f:=Q.comp (H:C(Page (2*r+1),Page (2*r+1)))
  have deg (b : Bool) : signedDegree (f.comp (p b))=signedDegree (v b:C(_,_)) := by
    have eqn : f.comp (p b)=(Q.comp (p b)).comp (v b:C(_,_)) := ContinuousMap.ext (fun z=>congrArg Q (act b z))
    rw [eqn]; exact qh _ _
  have eqdeg (b k:Bool) : signedDegree (f.comp (model r b))=signedDegree (f.comp (model r k)):=by
    cases b <;> cases k
    · rfl
    · exact model_degrees r f
    · exact (model_degrees r f).symm
    · rfl
  refine ⟨v,(deg false).symm.trans ((eqdeg _ _).trans (deg true)),?_⟩
  intro b s hs
  apply (model_embedded r (label J b)).injective
  change p b (v b _) = _
  rw [←act,read,along _ _ hs,←read K b s,lab]
  
private theorem flip_center (J : Arc.Strip r) : Center J (Arc.flip J) := by
  intro b; apply Subtype.ext; change J.chart (_,0)=J.chart (_,-0);rw [neg_zero];rfl

/-- Both bank angle maps have positive degree after exactly one
simultaneous choice of width direction. -/
theorem choose (normal : NormalForms) (ext : BoundaryTheorem) (J K : Arc.Strip r) (c : Center J K)
    (dj : Matching.Distinct J (Arc.coords r)) (dk : Matching.Distinct K (Arc.coords r))
    (oj : Ordinary J.boundary) (ok : Ordinary K.boundary) (oflip : Ordinary (Arc.flip K).boundary)
    (Q : C(Page (2*r+1),Circle)) (qh : ∀ b (v : Circle≃ₜCircle), signedDegree ((Q.comp (model r b)).comp (v:C(_,_)))=signedDegree (v:C(_,_))) :
    ∃ (L : Arc.Strip r) (v : Bool→Circle≃ₜCircle), (∀ t : I,L.chart (t,0)=K.chart (t,0)) ∧ Center J L ∧
    (∀ b,signedDegree (v b:C(_,_))=.ofAdd 1) ∧ ∀ b s,s∈Icc (-1:ℝ) 1 →
       v b (Arc.Coordinates J b s)=Arc.Coordinates L b s := by
  have cf : Center J (Arc.flip K):=fun b=>(c b).trans (flip_center K b)
  have df : Matching.Distinct (Arc.flip K) (Arc.coords r) := by
    have lab (b : Bool) : label K b=label (Arc.flip K) b:=
      congrArg (fun z=>(Arc.coords r z).1) (flip_center K b)
    change label (Arc.flip K) false ≠ label (Arc.flip K) true
    simpa only [←lab] using dk
  obtain ⟨v,deg,run⟩:=motion normal ext J K c dj dk oj ok Q qh
  obtain ⟨w,deg',back⟩:=motion normal ext J (Arc.flip K) cf dj df oj oflip Q qh
  have all {a : Bool→Circle≃ₜCircle} (same : signedDegree (a false:C(_,_))=signedDegree (a true:C(_,_)))
      (pos : signedDegree (a false:C(_,_))=.ofAdd 1) : ∀b,signedDegree (a b:C(_,_))=.ofAdd 1 := by
    intro b;cases b;exact pos;exact same.symm.trans pos
  by_cases plus : signedDegree (v false:C(_,_))=.ofAdd 1
  · exact ⟨K,v,fun _=>rfl,c,all deg plus,run⟩
  have fi : Injective (Arc.Coordinates J false):=fun x y eqn=>congrArg Prod.snd
    (J.embed.injective ((read J false x).symm.trans ((congrArg (model r _) eqn).trans (read J false y))))
  have opp:=BoundaryTraversal.opposite (v false) (w false) _ (Arc.Coordinates K false) fi (run false) (back false)
  obtain ⟨b,H,source,target⟩:=canonical (v false)
  have dg:=isoDegree H
  rw [source,target,dir_degree] at dg
  cases b
  · exact (plus dg).elim
  · have pos : signedDegree (w false:C(_,_))=.ofAdd 1:=by rw [opp,dg];rfl
    exact ⟨Arc.flip K,w,fun t=>congrArg (fun v=>K.chart (t,v)) neg_zero,cf,all deg' pos,back⟩

end EmbeddedSurfaces.Geometry.PhaseIX.Bordered.FreeEnds
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.FreeEnds.choose
