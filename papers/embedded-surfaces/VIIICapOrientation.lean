import VIIILocalPathSign
import CircleSlope
import Batteries.Tactic.OpenPrivate
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality

/-! The signed traversal of the closed parameter circle for the oriented cap. -/
noncomputable section
open CategoryTheory Set Function Topology ContinuousMap Manifold
open scoped unitInterval Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace EmbeddedSurfaces.Geometry.KnotChoice.CapOrientation
open Rim.Cutoff KnotClosure SourceDirection Rim OrientedCap RimIncidence KnotChartSign OAI.AlgebraicTopology.VanKampen
open TauCeti.HurewiczOne
local instance : Fact (0<(1:ℝ)):=⟨zero_lt_one⟩

private def wrap : C(ℝ,Circle) := (angleEquiv:C(_,_)).comp ⟨((↑):ℝ→AddCircle (1:ℝ)),continuous_quotient_mk'⟩
private theorem angle (r : ℝ) : wrap r=Circle.exp (2*Real.pi*r):=by simp [wrap,angleEquiv,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
private theorem period (r : ℝ) : wrap (r+1)=wrap r := by rw [angle,angle, mul_add,mul_one,Circle.exp_add_two_pi]
private theorem eq_mod {r s a : ℝ} (hr:r∈Ico a (a+1)) (hs:s∈Ico a (a+1)) (h : wrap r=wrap s) : r=s :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) hr hs).mp (angleEquiv.injective h)
private theorem size {L : C(ℝ,ℝ)} (emb : Function.Injective (wrap ∘ L)) (a b : ℝ) : L b<L a+1:=by
  by_contra! bad
  have p : L a+1∈range L:=(isPreconnected_range L.continuous).ordConnected.out
    (mem_range_self a) (mem_range_self b) ⟨by linarith,bad⟩
  obtain ⟨c,eqn⟩:=p
  have same : c=a:=emb (show wrap (L c)=wrap (L a) by rw [eqn,period])
  linarith [congrArg L same]

private theorem coordinates_at :
    (wrap (-1/2):ℂ).im≤0 ∧ (wrap (-1/4):ℂ).im≤0 ∧ (wrap 0:ℂ).im≤0 ∧
    (wrap (-1/2):ℂ).re<(wrap (-1/4):ℂ).re ∧ (wrap (-1/4):ℂ).re<(wrap 0:ℂ).re:=by
  simp only [angle,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re]
  rw [show 2*Real.pi*(-1/2) = -Real.pi by ring,show 2*Real.pi*(-1/4)= -(Real.pi/2) by ring]
  norm_num

private def realLine : C(ℝ,Line):=⟨fun x=>![x],by fun_prop⟩
private theorem line_inj : Function.Injective realLine:=fun _ _ eqn=>congrFun eqn 0

theorem chart_lift {W : ClassicalKnot} (F : FramedPresentation W) {o : Orientation 1 S₁}
    (orient : Increasing F.puncturePoint F.sourceAxes o)
    (axis : ∀ t,F.arc.arc t=puncturedKnot W F.puncturePoint F.sourceAxes F.ambientAxes t)
    (T : FramedTube F.cutoff) (b : Box T) :
    ∃ (u : C(Line,S₁)) (L : C(ℝ,ℝ)),PositiveChart o u ∧ StrictMono L ∧ (∀ a b,L b<L a+1) ∧
      ∀t,parameter b W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq (wrap (L t)) =u ![t] := by
  obtain ⟨u,pos,_,order⟩:=lower_order F orient axis T b
  let e : Circle ≃ₜ S₁ :=parameter b W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq
  let c : C(ℝ,Circle):=(e.symm:C(S₁,Circle)).comp (u.comp realLine)
  have ci : Function.Injective c:=e.symm.injective.comp (pos.1.injective.comp line_inj)
  obtain ⟨lo,mid,hi,lt₁,lt₂⟩:=coordinates_at
  obtain ⟨a,m,am,ea,em⟩:=order _ _ lo mid lt₁
  obtain ⟨m',d,m'd,em',ed⟩:=order _ _ mid hi lt₂
  have meq : m=m':=line_inj (pos.1.injective (em.trans em'.symm))
  subst m'
  have ca : c a=wrap (-1/2):=e.symm_apply_eq.mpr ea
  have cm : c m=wrap (-1/4):=e.symm_apply_eq.mpr em
  have cd : c d=wrap 0:=e.symm_apply_eq.mpr ed
  let p : C(ℝ,AddCircle (1:ℝ)):=(angleEquiv.symm:C(_,_)).comp c
  have start : ((-1/2:ℝ):AddCircle (1:ℝ))=p a:=angleEquiv.injective (by change wrap _=angleEquiv (angleEquiv.symm (c a)); rw [Homeomorph.apply_symm_apply,ca])
  obtain ⟨L,⟨la,cl⟩,_⟩:=(AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts p a (-1/2) start
  have lc (v : ℝ) : wrap (L v)=c v:=by
    change angleEquiv ((L v : ℝ):AddCircle (1:ℝ))=c v
    rw [show ((L v:ℝ):AddCircle (1:ℝ))=p v from congrFun cl v]
    exact angleEquiv.apply_symm_apply _
  have wi : Function.Injective (wrap ∘ L):= (funext lc : wrap ∘ L=c) ▸ ci
  have width :=size wi
  refine ⟨u,L,pos,?_,width,fun t=>by rw [lc]; exact e.apply_symm_apply _⟩
  rcases L.continuous.strictMono_of_inj (fun x y h=>wi (congrArg wrap h)) with inc|dec
  · exact inc
  have dm:=dec m'd
  have ma:=dec am
  have ad:=width d a
  rw [la] at ma ad
  have md : L m= -5/4 :=
    eq_mod (a:=(-3/2)) ⟨by linarith,by linarith⟩ (by norm_num)
      ((lc m).trans (cm.trans (by have h:=period (-5/4); convert h using 2; norm_num)))
  have dd : L d= -1 :=
    eq_mod (a:=(-3/2)) ⟨by linarith,by linarith⟩ (by norm_num)
      ((lc d).trans (cd.trans (by have h:=period (-1); convert h using 2; norm_num)))
  exfalso; linarith

open private descend from CircleSlope

def ofLoop {Y : Type} [TopologicalSpace Y] {x : Y} (a : Path x x) : Homology 1 Y :=
  H₁AddEquivHomology (TopCat.of Y) (loopClass a)

private theorem wrap_turn (t : I) : wrap t.val=Cutoff.turn t:=angle t.val

/-- An angular lift advancing by exactly one gives the same global singular
class as the counterclockwise turn, at every starting parameter. -/
theorem positive_loop {x : Circle} (q : Path x x) (D : C(I,ℝ))
    (ends : D 1=D 0+1) (lift : ∀ t,wrap (D t)=q t) : ofLoop q=ofLoop Cutoff.turn := by
  let a : C(I,ℝ):=⟨fun t=>D t-t.val,by fun_prop⟩
  have same : a 0=a 1:=by change D 0-0=D 1-1; rw [ends]; ring
  obtain ⟨B,hB⟩:=descend a same
  let F : C(Circle,Circle):=⟨fun z=>wrap (B z)*z,by fun_prop⟩
  have onClock (t : I) : F (Cutoff.turn t)=q t:=by
    change wrap (B (Cutoff.turn t))*Cutoff.turn t=_
    rw [hB,←wrap_turn,angle,angle,←Circle.exp_add,←lift,angle]
    congr 1; dsimp [a]; ring
  let H : (ContinuousMap.id Circle).Homotopy F:=
    {toFun :=fun w=>wrap (w.1.val*B w.2)*w.2,continuous_toFun:=by fun_prop
     map_zero_left:=fun z=>by simp [angle]
     map_one_left:=fun z=>by simp [F]}
  have cat : TopCat.Homotopy (𝟙 (TopCat.of Circle)) (TopCat.ofHom F):=H
  have he:=cat.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) 1
  have he' : (integralHomology 1).map (𝟙 (TopCat.of Circle))=(integralHomology 1).map (TopCat.ofHom F):=he
  have natural : ((integralHomology 1).map (TopCat.ofHom F)) (ofLoop Cutoff.turn)=ofLoop (Cutoff.turn.map F.continuous):=
    F.singularHomologyMap_loopClass Cutoff.turn
  have sameLoop:=loopClass_eq_of_apply_eq (X:=TopCat.of Circle) (Cutoff.turn.map F.continuous) q onClock
  rw [←he',(integralHomology 1).map_id] at natural
  exact (congrArg (H₁AddEquivHomology (TopCat.of Circle)) sameLoop).symm.trans natural.symm

private def cross : Path (-1/2:ℝ) (1/2) where
  toFun t := t.val - 1/2
  continuous_toFun:=by fun_prop
  source':=by norm_num
  target':=by norm_num

/-- Decompose one genuine positive turn into the ordered chart edge and a
return that avoids the chart center. The cap chart carries both paths. -/
theorem pieces {W : ClassicalKnot} (F : FramedPresentation W) {o : Orientation 1 S₁}
    (orient : Increasing F.puncturePoint F.sourceAxes o)
    (axis : ∀ t,F.arc.arc t=puncturedKnot W F.puncturePoint F.sourceAxes F.ambientAxes t)
    (T : FramedTube F.cutoff) (b : Box T) :
    let e:=parameter b W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq
    ∃ (u : C(Line,S₁)) (x y : Circle) (p : Path x y) (r : Path y x),
      PositiveChart o u ∧ (∀ t : I,e (p t)=u ![t.val-1/2]) ∧
      (∀t : I,e (r t)≠u 0) ∧ ofLoop (p.trans r)=ofLoop Cutoff.turn := by
  dsimp only
  let e:=parameter b W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq
  obtain ⟨u,L,pos,inc,width,hit⟩:=chart_lift F orient axis T b
  let l:=L (-1/2)
  let m:=L 0
  let h:=L (1/2)
  have lm : l<m:=inc (by norm_num : (-1/2:ℝ)<0)
  have mh : m<h:=inc (by norm_num : (0:ℝ)<1/2)
  have lim : h<l+1:=width _ _
  let A : Path l h:=cross.map L.continuous
  let R : Path h (l+1):=Path.segment h (l+1)
  let a : Path (wrap l) (wrap h):=A.map wrap.continuous
  let r : Path (wrap h) (wrap l) :=
    {toContinuousMap:=wrap.comp R.toContinuousMap
     source':=congrArg wrap R.source
     target':=(congrArg wrap R.target).trans (period _)}
  refine ⟨u,wrap l,wrap h,a,r,pos,fun t=>hit (t.val-1/2),?_,?_⟩
  · intro t eqn
    have h0 : (![0] : Line)=0:=by ext i; fin_cases i; rfl
    have same : wrap (R t)=wrap m:=e.injective (eqn.trans (h0 ▸ (hit 0).symm))
    have rs : R t∈Set.Icc h (l+1):=by
      rw [show R t=AffineMap.lineMap h (l+1) (t:ℝ) from rfl,AffineMap.lineMap_apply_module]
      simp only [smul_eq_mul]
      constructor <;> nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr lim.le),mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr lim.le)]
    have impossible:=eq_mod (a:=m) (r:=R t) (s:=m) ⟨by linarith [rs.1],by linarith [rs.2]⟩ (by simp) same
    linarith [rs.1]
  · apply positive_loop (a.trans r) (A.trans R).toContinuousMap
    · change (A.trans R) 1=(A.trans R) 0+1; rw [Path.source,Path.target]
    · intro t
      change wrap ((A.trans R) t)=(a.trans r) t
      rw [Path.trans_apply,Path.trans_apply]; split_ifs <;> rfl

/-- The actual cap parameter sends the literal counterclockwise turn in the
complex unit circle to the prescribed integral fundamental class of the knot source. -/
theorem parameter_positive {W : ClassicalKnot} (F : FramedPresentation W) {o : Orientation 1 S₁}
    (orient : Increasing F.puncturePoint F.sourceAxes o)
    (axis : ∀ t,F.arc.arc t=puncturedKnot W F.puncturePoint F.sourceAxes F.ambientAxes t)
    (T : FramedTube F.cutoff) (b : Box T) :
    let e:=parameter b W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq
    Seed.hOne (e:C(Circle,S₁)) (ofLoop Cutoff.turn)=o 1 := by
  let e : Circle ≃ₜ S₁:=parameter b W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq
  obtain ⟨u,x,y,p,r,pos,along,avoid,plus⟩:=pieces F orient axis T b
  change Seed.hOne (e : C(Circle,S₁)) (ofLoop Cutoff.turn)=_
  rw [←plus]
  have nat:Seed.hOne (e:C(Circle,S₁)) (ofLoop (p.trans r))=ofLoop ((p.trans r).map e.continuous):=
    (e:C(Circle,S₁)).singularHomologyMap_loopClass _
  rw [nat,Path.map_trans]
  exact local_path_sign u pos _ _ (p.map e.continuous) (r.map e.continuous) along avoid

/-- The same normalized parallel on the classical torus has linking zero and
follows the given orientation of the closed source once. -/
theorem preferred {W : ClassicalKnot} (F : FramedPresentation W) {o : Orientation 1 S₁}
    (orient : Increasing F.puncturePoint F.sourceAxes o)
    (axis : ∀ t,F.arc.arc t=puncturedKnot W F.puncturePoint F.sourceAxes F.ambientAxes t)
    (T : FramedTube F.cutoff) (χ : Loops _ (FramedTube.endCircle F.cutoff 1) →* Zc)
    (pos : χ (meridian (FramedTube.endCircle F.cutoff) 1)=.ofAdd 1) :
    let N:=T.normalizedTube χ
    ∃ b : Box N, ∃ η : Loops (Circle×Circle) ((1:Circle),(1:Circle))→*Zc,
      η normalClass=.ofAdd 1 ∧ η parallelClass=1 ∧
      (∀ u, (edge 1 1 u).2=.ofAdd 1 → η u=1 → u=parallelClass) ∧
      (let e:=parameter b W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq
       Seed.hOne (e:C(Circle,S₁)) (ofLoop Cutoff.turn)=o 1) ∧
      let E:=presentedComplement F.arc W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq
      let h:=(track N ⟨b.R,b.large.le⟩ 1).map E.continuous
      let tor:=torus b W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq
      RoofStep.rebase h (onLoops tor (1,1) parallelClass)=
        onLoops (E:C(OpenComplement F.arc.arc,OpenComplement W.val)) _ (N.constantLongitude 1) := by
  obtain ⟨b,η,mer,lon,unique,based⟩:=F.unique_preferred_class T χ pos
  exact ⟨b,η,mer,lon,unique,parameter_positive F orient axis _ b,based⟩

/-- The holonomy of the positive cover and the orientation of every capped
core are certified for exactly the same parametrized representative. -/
theorem signed {o₁ : Orientation 1 S₁} {o₃ : Orientation 3 S₃} (disks : PalaisArc.Disks) (J : Covered o₁ o₃) :
    ∃ (W : ClassicalKnot) (h : S₃ ≃ₘ⟮𝓡 3,𝓡 3⟯ S₃) (F : FramedPresentation W)
      (pair : ∀ x,h (J.knot.val x)=W.val x),
      (ContinuousMap.id S₃).Homotopic (h.toHomeomorph : C(_,_)) ∧
      Increasing F.puncturePoint F.sourceAxes o₁ ∧
      (∀ t,F.arc.arc t=puncturedKnot W F.puncturePoint F.sourceAxes F.ambientAxes t) ∧
      (∀ (T : FramedTube F.cutoff) (b : Box T),
        let e:=parameter b W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq
        Seed.hOne (e:C(Circle,S₁)) (ofLoop Cutoff.turn)=o₁ 1) ∧
      let change:=(complementHomeomorph h.toHomeomorph (Homeomorph.refl S₁) pair).symm
      let E:=(presentedComplement F.arc W F.puncturePoint F.sourceAxes F.ambientAxes F.image_eq).trans change
      J.cover.inCoordinates (sliceBaseChange F.cutoff J.cover E) (meridian F.cutoff.normalCircle 1)=.ofAdd 1 := by
  obtain ⟨W,h,F,pair,hom,orient,axis,sign⟩:=SourceDirection.signed disks J
  exact ⟨W,h,F,pair,hom,orient,axis,parameter_positive F orient axis,sign⟩

end EmbeddedSurfaces.Geometry.KnotChoice.CapOrientation
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.CapOrientation.chart_lift

#print axioms EmbeddedSurfaces.Geometry.KnotChoice.CapOrientation.pieces

#print axioms EmbeddedSurfaces.Geometry.KnotChoice.CapOrientation.parameter_positive
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.CapOrientation.preferred

#print axioms EmbeddedSurfaces.Geometry.KnotChoice.CapOrientation.signed
