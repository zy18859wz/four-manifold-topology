import IXTwoBanks
import IXSurfaceSlitPaste
import IXSlitGenus
import IXBoundaryTraversal

/-! Match a pair of actual strips with a prescribed sign on both old
boundary circles. Gluing the second strip with its width reversed switches
the degree at one end; the page's integral bank relation fixes the other. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace EmbeddedSurfaces.Geometry.PhaseIX.Bordered.Arc
open Rim Rim.History ArcMarked Seed ProductMarking PageBoundary SurfaceBanks SurfaceSlit
open private Relative.endTime from VIIIRelativeSurface
open private SurfaceBanks.parametrization SurfaceBanks.parametrization_apply SurfaceBanks.degree_congr from VIIIBoundaryClassification
open private canonical isoDegree dir_degree from VIIIBoundaryInterpolation
abbrev Strip (r : ℕ) := Ribbon (perimeter (2*r+1))
abbrev coords (r : ℕ) := (Reflection.bankParam r).symm
variable {r : ℕ}

def Anchored (J : Strip r) : Prop := ∀ b,J.chart (Relative.endTime b,0)=model r b 1
def flip (J : Strip r) : Strip r :=
  let t := (Homeomorph.refl I).prodCongr (Homeomorph.neg ℝ)
  ⟨J.chart.comp (t:C(I×ℝ,I×ℝ)),J.embed.comp t.isOpenEmbedding,fun u s=>J.ends u (-s)⟩
theorem flip_anchored {J : Strip r} (h : Anchored J) : Anchored (flip J) := by
  intro b; change J.chart (Relative.endTime b,-0)=_; rw [neg_zero]; exact h b

private theorem label (J : Strip r) (h : Anchored J) (b : Bool) : Matching.label J (coords r) b=b := by
  have e : Relative.trace J b 0=Reflection.bankParam r (b,1) :=
    Subtype.ext ((h b).trans (Reflection.bankParam_val r b 1).symm)
  change ((Reflection.bankParam r).symm (Relative.trace J b 0)).1=_
  rw [e,Homeomorph.symm_apply_apply]
theorem distinct (J : Strip r) (h : Anchored J) : Matching.Distinct J (coords r) := by
  change Matching.label J (coords r) false ≠ Matching.label J (coords r) true
  rw [label J h,label J h]; decide

private theorem marked_component (r : ℕ) (b : Bool) : Matching.component (coords r) b=range (model r b) := by
  ext y; constructor
  · rintro ⟨z,rfl,side⟩
    let a:=coords r z
    have e : (b,a.2)=a := Prod.ext side.symm rfl
    refine ⟨a.2,(Reflection.bankParam_val ..).symm.trans ?_⟩
    rw [e]; exact congrArg Subtype.val ((Reflection.bankParam r).apply_symm_apply z)
  · rintro ⟨z,rfl⟩
    exact ⟨Reflection.bankParam r (b,z),Reflection.bankParam_val ..,
      congrArg Prod.fst ((Reflection.bankParam r).symm_apply_apply (b,z))⟩

def Coordinates (J : Strip r) (b : Bool) : C(ℝ,Circle) :=
  ContinuousMap.snd.comp ((coords r:C(_,Bool×Circle)).comp (Relative.trace J b))

theorem trace_eq (J : Strip r) (h : Anchored J) (b : Bool) (s : ℝ) :
    model r b (Coordinates J b s)=J.chart (Relative.endTime b,s) := by
  let z:=Relative.trace J b s
  have pos : (coords r z).1=b := (TotallyDisconnectedSpace.eq_of_continuous _
    (continuous_fst.comp ((coords r).continuous.comp (Relative.trace J b).continuous)) s 0).trans (label J h b)
  have e : (b,Coordinates J b s)=coords r z:=Prod.ext pos.symm rfl
  exact (Reflection.bankParam_val ..).symm.trans ((congrArg (fun v=>(Reflection.bankParam r v).val) e).trans
    (congrArg Subtype.val ((Reflection.bankParam r).apply_symm_apply z)))

structure Motion (J K : Strip r) where
  map : Page (2*r+1) ≃ₜ Page (2*r+1)
  angles : Bool → Circle ≃ₜ Circle
  along (b : Bool) (z : Circle) : map (model r b z)=model r b (angles b z)
  band (t : I) (s : ℝ) : s∈Icc (-1:ℝ) 1 → map (J.chart (t,s))=K.chart (t,s)

theorem motion (N : NormalForms) (B : BoundaryTheorem) (J K : Strip r)
    (hj : Anchored J) (hk : Anchored K) (oj : Ordinary J.boundary) (ok : Ordinary K.boundary) :
    Nonempty (Motion J K) := by
  let old := CutSurface.model_page r
  let := old.1
  let := old.2.1
  let := old.2.2.1
  have dj:=distinct J hj
  have dk:=distinct K hk
  obtain ⟨h,band,sets⟩:=Matching.bands J (coords r) K dj dk (Characters.match_cuts N B J K (coords r) dj dk oj ok)
  let a (b : Bool):=(h:C(Page (2*r+1),Page (2*r+1))).comp (model r b)
  have im (b : Bool) : range (a b)=range (model r b) := by
    rw [show range (a b)=h '' range (model r b) from range_comp h _]
    simpa only [label J hj,label K hk,marked_component] using sets b
  let v (b : Bool):=SurfaceBanks.parametrization (a b) (model r b) (h.isEmbedding.comp (model_embedded r b))
    (model_embedded r b) (im b)
  exact ⟨⟨h,v,fun b z=>(SurfaceBanks.parametrization_apply (a b) (model r b) _ _ (im b) z).symm,band⟩⟩

private theorem Motion.based {J K : Strip r} (m : Motion J K) (hj : Anchored J) (hk : Anchored K) (b : Bool) :
    m.angles b 1=1 := by
  apply (model_embedded r b).injective
  exact (m.along b 1).symm.trans ((congrArg m.map (hj b).symm).trans ((m.band _ 0 (by constructor <;> norm_num)).trans (hk b)))

private theorem Motion.degrees {J K : Strip r} (m : Motion J K) (Q : C(Page (2*r+1),Circle))
    (hq : ∀ b,(Q.comp (model r b)).Homotopic (.id Circle)) :
    signedDegree (m.angles false:C(_,_))=signedDegree (m.angles true:C(_,_)) := by
  let f:=Q.comp (m.map:C(Page (2*r+1),Page (2*r+1)))
  have deg (b : Bool) : signedDegree (f.comp (model r b))=signedDegree (m.angles b:C(_,_)) := by
    have e : f.comp (model r b)=(Q.comp (model r b)).comp (m.angles b:C(_,_)) :=
      ContinuousMap.ext (fun z=>congrArg Q (m.along b z))
    rw [e]; apply SurfaceBanks.degree_congr
    simpa only [ContinuousMap.id_comp] using Homotopic.comp (hq b) (.refl (m.angles b:C(Circle,Circle)))
  exact (deg false).symm.trans ((model_degrees r f).trans (deg true))

/-- One of the two ways of matching the width preserves both signed bank
turns. It sends the whole parametrized center arc to the intended center. -/
theorem positive (N : NormalForms) (B : BoundaryTheorem) {J K : Strip r}
    (hj : Anchored J) (hk : Anchored K) (ordinary : ∀ L : Strip r,Anchored L → Ordinary L.boundary)
    (Q : C(Page (2*r+1),Circle)) (hq : ∀ b,(Q.comp (model r b)).Homotopic (.id Circle)) :
    ∃ (h : Page (2*r+1) ≃ₜ Page (2*r+1)) (v : Bool→Circle≃ₜCircle),
      (∀ t : I,h (J.chart (t,0))=K.chart (t,0)) ∧
      (∀ b z,h (model r b z)=model r b (v b z)) ∧
      (∀ b,v b 1=1) ∧ ∀ b,signedDegree (v b:C(_,_))=.ofAdd 1 := by
  obtain ⟨m⟩:=motion N B J K hj hk (ordinary J hj) (ordinary K hk)
  obtain ⟨k⟩:=motion N B J (flip K) hj (flip_anchored hk) (ordinary J hj) (ordinary _ (flip_anchored hk))
  let f:=Coordinates J false
  let g:=Coordinates K false
  have jf (s : ℝ) : model r false (f s)=J.chart (0,s):=trace_eq J hj false s
  have kg (s : ℝ) : model r false (g s)=K.chart (0,s):=trace_eq K hk false s
  have fi : Injective f := fun x y e=>congrArg Prod.snd (J.embed.injective ((jf x).symm.trans ((congrArg (model r false) e).trans (jf y))))
  have fw (s : ℝ) (hs : s∈Icc (-1:ℝ) 1) : m.angles false (f s)=g s := by
    apply (model_embedded r false).injective
    rw [←m.along,jf,m.band _ _ hs,kg]
  have rv (s : ℝ) (hs : s∈Icc (-1:ℝ) 1) : k.angles false (f s)=g (-s) := by
    apply (model_embedded r false).injective
    rw [←k.along,jf,k.band _ _ hs,kg]; rfl
  have opp:=BoundaryTraversal.opposite _ _ f g fi fw rv
  have zero : (0:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have all {L : Strip r} (a : Motion J L) (pos : signedDegree (a.angles false:C(_,_))=.ofAdd 1) :
      ∀ b,signedDegree (a.angles b:C(_,_))=.ofAdd 1 := by
    intro b; cases b; exact pos; exact (a.degrees Q hq).symm.trans pos
  by_cases hm : signedDegree (m.angles false:C(_,_))=.ofAdd 1
  · exact ⟨m.map,m.angles,fun t=>m.band t 0 zero,m.along,m.based hj hk,all m hm⟩
  obtain ⟨b,H,source,target⟩:=canonical (m.angles false)
  have dg:=isoDegree H
  rw [source,target,dir_degree] at dg
  cases b
  · exact (hm dg).elim
  · have pos : signedDegree (k.angles false:C(_,_))=.ofAdd 1 := by rw [opp,dg]; rfl
    refine ⟨k.map,k.angles,?_,k.along,k.based hj (flip_anchored hk),all k pos⟩
    intro t
    exact (k.band t 0 zero).trans (congrArg (fun s=>K.chart (t,s)) (neg_zero))
end EmbeddedSurfaces.Geometry.PhaseIX.Bordered.Arc
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.Arc.motion
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.Arc.positive
