import VIIIKnotChartSign
import VIIIClassicalSupply

/-! A chart-positive primitive normal turn on the original closed knot.
The parametrized straight end supplies the pair charts; their two independent
orientation choices reparameterize the same normal circle by a homeomorphism. -/
noncomputable section
open Topology Set Function ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace EmbeddedSurfaces.Geometry.KnotChoice.ClassicalSupply
open Rim RimIncidence Rim.Cutoff KnotChartSign KnotClosure
open Group.Abelianization
private theorem ab_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (p : X) :
    Group.Abelianization.map (onLoops (g.comp f) p) =
      (Group.Abelianization.map (onLoops g (f p))).comp (Group.Abelianization.map (onLoops f p)) := by
  apply Group.Abelianization.hom_ext
  exact MonoidHom.ext fun x=>congrArg of (onLoops_comp _ _ _ _)

private theorem end_bij {k : LongArc} {s : Cutoff k} (T : FramedTube s) (z : Circle) :
    Bijective (Group.Abelianization.map (onLoops (FramedTube.endCircle s) z)) := by
  rw [←TubeOverlap.on_circle T,ab_comp]
  let : PathConnectedSpace (TubeOverlap.U k) := k.complement_pathConnected
  let := TubeOverlap.contractible T
  let := TubeOverlap.connected T
  let E := MulEquiv.ofBijective (onLoops (TubeOverlap.circle T) z)
    (Puncture.all_basepoints _ (TubeOverlap.circle_bijective T) z)
  exact (TubeCover.ab_bijective k.closedEmbedding.isClosed_range.isOpen_compl T.tube.open_target
    (TubeOverlap.cover T) (TubeOverlap.circle T z)).comp E.abelianizationCongr.bijective

private theorem primitive {Y : Type} [TopologicalSpace Y] (f : C(Circle,Y))
    (h : Bijective (Group.Abelianization.map (onLoops f 1))) :
    ∃ e : Group.Abelianization (FundamentalGroup Y (f 1)) ≃* Zc,
      e (of (FundamentalGroup.fromPath (.mk (turn.map f.continuous)))) = .ofAdd 1 := by
  let a := MulEquiv.ofBijective (Group.Abelianization.map (onLoops f 1)) h
  let b := (winding (1:Circle)).abelianizationCongr.trans Group.Abelianization.equivOfComm.symm
  let c := a.symm.trans b
  let d := (MulEquiv.inv' (FundamentalGroup Y (f 1))).abelianizationCongr
  refine ⟨(d.trans c).trans (MulEquiv.inv Zc),?_⟩
  let t := toLoop (.mk turn)
  have ht : c (of (onLoops f 1 t))=.ofAdd 1 := by
    change b (a.symm (a (of t)))=_
    rw [a.symm_apply_apply]
    exact winding_turn
  change (c (of (onLoops f 1 t)⁻¹))⁻¹=_
  rw [map_inv,map_inv,inv_inv,ht]

private def split : Space ≃ₜ Line × (Fin 2→ℝ) where
  toEquiv := (Fin.appendEquiv 1 2).symm
  continuous_toFun := (continuous_pi fun _=>continuous_apply _).prodMk (continuous_pi fun _=>continuous_apply _)
  continuous_invFun := Fin.continuous_append 1 2

private def swapPlane : (Fin 2→ℝ) ≃ₜ (Fin 2→ℝ) := History.ProductChartTurn.switch 0
private def swappedCircle : Circle ≃ₜ Circle :=
  (Homeomorph.inv Circle).trans (Homeomorph.mulLeft (⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩ : Circle))

private theorem swapped_coordinates (z : Circle) :
    History.ProductChartTurn.normal (swapPlane ![(z:ℂ).re,(z:ℂ).im]) = ((swappedCircle z : Circle):ℂ) := by
  change Complex.equivRealProdCLM.symm ((z:ℂ).im,(z:ℂ).re) = Complex.I * ((z⁻¹:Circle):ℂ)
  rw [Circle.coe_inv_eq_conj]
  apply Complex.ext <;> simp

private def inverseChart {k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : StandardSphere k) (L : Euclid k ≃L[ℝ] V) : C(V,StandardSphere k) :=
  ⟨(Rim.puncture p L).symm,((Rim.puncture p L).symm.isOpenEmbedding (Rim.puncture_target p L)).continuous⟩

variable {K W : ClassicalKnot} (h : S₃ ≃ₜ S₃) (pair : ∀ x,h (K.val x)=W.val x)
    (P : FramedPresentation W)
private abbrev exterior := (presentedComplement P.arc W P.puncturePoint P.sourceAxes P.ambientAxes P.image_eq).trans
  (complementHomeomorph h (Homeomorph.refl S₁) pair).symm
private def axis : C(Line,ℝ) := ⟨fun a=>Real.exp (a 0)+P.cutoff.radius, by fun_prop⟩
private theorem axis_open : IsOpenEmbedding (axis P) :=
  (Homeomorph.addRight P.cutoff.radius).isOpenEmbedding.comp
    (Real.isOpenEmbedding_exp.comp (Homeomorph.funUnique (Fin 1) ℝ).isOpenEmbedding)
private abbrev sourceChart := (inverseChart P.puncturePoint P.sourceAxes).comp (axis P)
private abbrev plane := History.ProductChartTurn.normal.trans (Homeomorph.smulOfNeZero P.cutoff.d P.cutoff.hd.ne' : ℂ ≃ₜ ℂ)
private abbrev ambientChart (A : Line ≃ₜ Line) : C(Space,S₃) :=
  (h.symm : C(S₃,S₃)).comp ((inverseChart (W.val P.puncturePoint) P.ambientAxes).comp
    ((ContinuousMap.prodMap ((axis P).comp (A : C(Line,Line))) (plane P : C(Fin 2→ℝ,ℂ))).comp (split : C(Space,Line × (Fin 2→ℝ)))))

private theorem at_axis (exactParam : ∀ t,P.arc.arc t=puncturedKnot W P.puncturePoint P.sourceAxes P.ambientAxes t)
    (t : ℝ) (ht : P.cutoff.radius<t) :
    (inverseChart (W.val P.puncturePoint) P.ambientAxes) (t,0) =
      W.val (inverseChart P.puncturePoint P.sourceAxes t) := by
  let x:=inverseChart P.puncturePoint P.sourceAxes t
  have hx : x≠P.puncturePoint := by
    have fit:=(Rim.puncture P.puncturePoint P.sourceAxes).map_target (x:=t) (by simp)
    simpa [x,inverseChart] using fit
  have line : P.arc.arc t=(t,0) := P.arc.straightOutside t
    (P.cutoff.large.trans (ht.le.trans (le_abs_self _)))
  change (Rim.puncture (W.val P.puncturePoint) P.ambientAxes).symm (t,0)=W.val x
  rw [←line,exactParam]
  apply (Rim.puncture _ _).left_inv
  simpa [x,inverseChart] using fun e=>hx (W.property.isEmbedding.injective e)

private theorem ambient_append (A : Line ≃ₜ Line) (a : Line) (b : Fin 2→ℝ) :
    ambientChart h P A (Fin.append a b) = h.symm (inverseChart (W.val P.puncturePoint)
      P.ambientAxes (axis P (A a),plane P b)) := by
  let F (t : Line × (Fin 2→ℝ)) := h.symm (inverseChart (W.val P.puncturePoint) P.ambientAxes
    (axis P (A t.1),plane P t.2))
  have eqn : split (Fin.append a b) = (a,b) := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  change F (split (Fin.append a b)) = F (a,b)
  exact congrArg F eqn

include pair in
private theorem hits (u : ℝ) (hu : P.cutoff.radius<u) (z : ℂ) :
    h.symm (inverseChart (W.val P.puncturePoint) P.ambientAxes (u,z))∈range K.val ↔ z=0 := by
  let y:=inverseChart (W.val P.puncturePoint) P.ambientAxes (u,z)
  have eqr : h.symm y ∈ range K.val ↔ y∈range W.val := by
    constructor
    · rintro ⟨w,ew⟩
      exact ⟨w,(pair w).symm.trans ((congrArg h ew).trans (h.apply_symm_apply _))⟩
    · rintro ⟨w,ew⟩
      exact ⟨w,by rw [←ew,←pair,h.symm_apply_apply]⟩
  have hr := (punctured_range W P.puncturePoint P.sourceAxes P.ambientAxes (u,z)).symm
  rw [←P.image_eq] at hr
  have gt : P.cutoff.radius < ‖((u,z):Slice)‖ := hu.trans_le ((le_abs_self u).trans (le_max_left _ _))
  have off : ((u,z):Slice) ∉ range P.arc.arc ↔ z≠0 :=
    P.arc.off_axis_iff P.cutoff.large P.cutoff.bounded gt
  exact eqr.trans (hr.trans (not_iff_not.mp off))

private theorem plane_zero : plane P 0=0 := by
  change P.cutoff.d • History.ProductChartTurn.normal 0=0
  rw [History.ProductChartTurn.normal_zero,smul_zero]
private theorem axis_gt (a : Line) : P.cutoff.radius<axis P a := lt_add_of_pos_left _ (Real.exp_pos _)
private theorem axis_zero : axis P 0=P.cutoff.d := by simp [axis,Cutoff.d,add_comm]

private theorem at_turn (z : Circle) :
    ((exterior h pair P) (FramedTube.endCircle P.cutoff z)).val =
      h.symm (inverseChart (W.val P.puncturePoint) P.ambientAxes (P.cutoff.d,P.cutoff.d • (z:ℂ))) := rfl

private theorem turn_coords (t : unitInterval) :
    ![((turn t):ℂ).re,((turn t):ℂ).im] =
      ![Real.cos (2*Real.pi*t.val),Real.sin (2*Real.pi*t.val)] := by
  have hit : ((turn t):ℂ) = Complex.exp ((2*Real.pi*t.val:ℝ)*Complex.I) := Circle.coe_exp _
  rw [hit,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]

private theorem tail_homology {k : LongArc} {s : Cutoff k} (T : FramedTube s) {Y : Type} [TopologicalSpace Y]
    (E : OpenComplement k.arc ≃ₜ Y) (d : Circle ≃ₜ Circle) :
    Bijective (Group.Abelianization.map (onLoops ((E : C(OpenComplement k.arc,Y)).comp
      ((FramedTube.endCircle s).comp (d : C(Circle,Circle)))) 1)) := by
  rw [ab_comp,ab_comp]
  exact (loopEquiv E.toHomotopyEquiv _).abelianizationCongr.bijective.comp
    ((end_bij T _).comp (loopEquiv d.toHomotopyEquiv _).abelianizationCongr.bijective)

private theorem select_normal (o₃ : Orientation 3 S₃) (v : C(Space,S₃)) (hv : IsOpenEmbedding v) :
    ∃ (N : (Fin 2→ℝ) ≃ₜ (Fin 2→ℝ)) (C : Circle ≃ₜ Circle) (V : C(Space,S₃)), PositiveChart o₃ V ∧
        (∀ (a : Line) (b : Fin 2→ℝ),V (Fin.append a b) = v (Fin.append a (N b))) ∧ N 0=0 ∧
        ∀ z : Circle, History.ProductChartTurn.normal (N ![(z:ℂ).re,(z:ℂ).im])=((C z:Circle):ℂ) := by
  rcases Normal.positive o₃ v hv with pos|pos
  · exact ⟨Homeomorph.refl _,Homeomorph.refl _,v,pos,fun _ _=>rfl,rfl,fun z=>Complex.ext rfl rfl⟩
  · refine ⟨swapPlane,swappedCircle,v.comp (swapNormal : C(Space,Space)),pos,?_,rfl,swapped_coordinates⟩
    intro a b
    apply congrArg v
    ext i
    fin_cases i <;> rfl

include h pair in
theorem positive_in_presentation (o₁ : Orientation 1 S₁) (o₃ : Orientation 3 S₃)
    (exactParam : ∀ t,P.arc.arc t=puncturedKnot W P.puncturePoint P.sourceAxes P.ambientAxes t) :
    ∃ (p : OpenComplement K.val) (m : Path p p),IsPositiveMeridian K.val o₁ o₃ m.toContinuousMap ∧
      ∃ e : Group.Abelianization (FundamentalGroup _ p) ≃* Zc,
        e (of (FundamentalGroup.fromPath (.mk m)))=.ofAdd 1 := by
  let u := sourceChart P
  have hu : IsOpenEmbedding u :=
    ((Rim.puncture _ _).symm.isOpenEmbedding (Rim.puncture_target _ _)).comp (axis_open P)
  have tangent : ∃ A : Line ≃ₜ Line, A 0=0 ∧ PositiveChart o₁ (u.comp (A : C(_,_))) := by
    rcases Tangent.positive o₁ u hu with pos|pos
    · exact ⟨Homeomorph.refl _,rfl,pos⟩
    · exact ⟨reverseLine,rfl,pos⟩
  obtain ⟨A,A0,posU⟩:=tangent
  let v:=ambientChart h P A
  have hv : IsOpenEmbedding v := h.symm.isOpenEmbedding.comp
    (((Rim.puncture _ _).symm.isOpenEmbedding (Rim.puncture_target _ _)).comp
      ((((axis_open P).comp A.isOpenEmbedding).prodMap (plane P).isOpenEmbedding).comp split.isOpenEmbedding))
  obtain ⟨N,C,V,posV,app,zero,cc⟩:=select_normal o₃ v hv
  let E:=exterior h pair P
  let f : C(Circle,OpenComplement K.val) := (E : C(_,_)).comp ((FramedTube.endCircle P.cutoff).comp (C : C(_,_)))
  let m:=turn.map f.continuous
  have coord (a : Line) (b : Fin 2→ℝ) : V (Fin.append a b)=
      h.symm (inverseChart (W.val P.puncturePoint) P.ambientAxes (axis P (A a),plane P (N b))) :=
    (app a b).trans (ambient_append h P A a (N b))
  have hpos : IsPositiveMeridian K.val o₁ o₃ m.toContinuousMap := by
    refine ⟨u.comp (A : C(Line,Line)),V,posU,posV,?_,?_,?_⟩
    · intro a
      rw [coord,zero,plane_zero]
      apply h.injective
      rw [h.apply_symm_apply,pair]
      exact at_axis P exactParam _ (axis_gt P _)
    · intro a b
      rw [coord]
      apply (hits h pair P _ (axis_gt P _) _).trans
      have po : plane P (N 0)=0 := (congrArg (plane P) zero).trans (plane_zero P)
      exact (congrArg (fun t : ℂ=>plane P (N b)=t) po.symm).to_iff.trans ((plane P).injective.comp N.injective).eq_iff
    · intro t
      rw [coord,A0,axis_zero]
      have eqn := cc (turn t)
      rw [turn_coords] at eqn
      exact (at_turn h pair P (C (turn t))).trans
        (congrArg (fun z : ℂ=>h.symm (inverseChart (W.val P.puncturePoint) P.ambientAxes
          (P.cutoff.d,P.cutoff.d • z))) eqn.symm)
  exact ⟨f 1,m,hpos,primitive f (tail_homology P.tube E C)⟩

/-- Every bare classical knot has a chart-positive abelianization generator
once ordinary long-knot closure, isotopy extension and relative tubular
neighborhoods are available. No cover or marking of a complement is an input. -/
theorem positiveGenerator (closure : ClosureSurjective) (extend : ExtendIsotopy) (tubular : RelativeTubular)
    (o₁ : Orientation 1 S₁) (o₃ : Orientation 3 S₃) : PositiveGenerator o₁ o₃ := by
  intro K
  obtain ⟨W,h,P,_,pair,exactParam⟩:=parameterized_presentation closure extend tubular K
  exact positive_in_presentation h.toHomeomorph pair P o₁ o₃ exactParam

end EmbeddedSurfaces.Geometry.KnotChoice.ClassicalSupply
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.ClassicalSupply.positiveGenerator
