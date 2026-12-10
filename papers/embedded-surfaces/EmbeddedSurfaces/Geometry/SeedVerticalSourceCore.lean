import EmbeddedSurfaces.Geometry.SeedVerticalTopologicalBlock
import EmbeddedSurfaces.Geometry.SeedSeamLongitudes
import EmbeddedSurfaces.Geometry.RimSourceSlope

/-! The actual based core of the topological vertical block. Any reference
path in the closed cylinder gives the same conjugated oriented turn. In
particular one may travel to the positive cutoff end and return as in
the source-slope convention for smooth rim surgery. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.VerticalSourceCore
open Rim.Cutoff Rim.RoofStep RimIncidence ProductMarking BoundaryCircles
open VerticalTopologicalBlock HorizontalBank PolygonTransport
attribute [local irreducible] ProductMarking.actual

def slice (h : unitInterval) : C(Circle,Circle × unitInterval) :=
  (ContinuousMap.id _).prodMk (ContinuousMap.const _ h)

private theorem circle_rebase (b : Path (1:Circle) 1) (w : Loops Circle 1) : rebase b w = w := by
  let v:=toLoop (Path.Homotopic.Quotient.mk b)
  have e : rebase b w=v*w*v⁻¹ := by
    apply toPathClass_injective
    change .mk b ▷ toPathClass w ▷ (.mk b : Arrow _ _).symm = (toPathClass v ▷ toPathClass w) ▷ (toPathClass v).symm
    simp [v,Path.Homotopic.Quotient.trans_assoc]
  rw [e]
  apply (winding 1).injective
  rw [map_mul,map_mul,map_inv,mul_comm ((winding 1) v),mul_assoc,mul_inv_cancel,mul_one]

private theorem projection (t : unitInterval) (w : Loops Circle 1) :
    onLoops (ContinuousMap.fst : C(Circle × unitInterval,Circle)) (1,t) (onLoops (slice t) 1 w)=w := by
  let F := (ContinuousMap.fst : C(Circle × unitInterval,Circle))
  have ident {x y : Circle} (p : Arrow x y) : p.map (ContinuousMap.id _)=p := by
    induction p using Path.Homotopic.Quotient.ind with | mk p => rfl
  apply ((onLoops_comp (slice t) F 1 w).symm).trans
  apply toPathClass_injective
  exact ident (toPathClass w)

private theorem independent {h k : unitInterval} (b : Path ((1:Circle),h) (1,k)) (w : Loops Circle 1) :
    rebase b (onLoops (slice k) 1 w)=onLoops (slice h) 1 w := by
  let : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  apply (product 1 h).injective
  apply Prod.ext _ (Subsingleton.elim ..)
  let F := (ContinuousMap.fst : C(Circle × unitInterval,Circle))
  let c : Path (1:Circle) 1 := b.map F.continuous
  exact (rebase_naturality F b (onLoops (slice k) 1 w)).trans
    ((congrArg (rebase c) (projection k w)).trans ((circle_rebase c w).trans (projection h w).symm))

section Southern
variable {g : ℕ} (hg : 0<g)

def strip (i : CircuitIndex.Color g) (angle : Circle ≃ₜ Clock) : C(Circle × unitInterval,surface g) :=
  (VerticalAnnuli.annuli g hg).comp
    (((ContinuousMap.const _ i).prodMk (angle : C(_, _))).prodMap (ContinuousMap.id _))

def coreCircle (i : CircuitIndex.Color g) (angle : Circle ≃ₜ Clock) : C(Circle,surface g) :=
  (cylinder hg i angle).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (0:ℝ)))

theorem coreCircle_value (i : CircuitIndex.Color g) (angle : Circle ≃ₜ Clock) (z : Circle) :
    coreCircle hg i angle z = cylinder hg i angle (z,0) := rfl

/-- Slide the oriented core up the actual annulus with arbitrary basing
in that annulus, even when its circular component winds. -/
theorem slide (i : CircuitIndex.Color g) (angle : Circle ≃ₜ Clock)
    (b : Path ((1:Circle),(1:unitInterval)) (1,height 0)) (w : Loops Circle 1) :
    rebase (b.map (strip hg i angle).continuous) (onLoops (coreCircle hg i angle) 1 w) =
      onLoops ((strip hg i angle).comp (slice 1)) 1 w := by
  let S:=strip hg i angle
  change rebase (b.map S.continuous) (onLoops (S.comp (slice (height 0))) 1 w) = _
  exact (congrArg (rebase (b.map S.continuous)) (onLoops_comp (slice (height 0)) S 1 w)).trans
    ((rebase_naturality S b (onLoops (slice (height 0)) 1 w)).symm.trans
      ((congrArg (onLoops S (1,1)) (independent b w)).trans (onLoops_comp (slice 1) S 1 w).symm))

private theorem clock_turn (t : unitInterval) : angleEquiv.symm (turn t)=(t.val:Clock) := by
  apply angleEquiv.injective
  rw [Homeomorph.apply_symm_apply]
  simp [angleEquiv,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,turn]

private theorem clock_one : angleEquiv.symm 1=0 := by simpa using clock_turn 0

theorem starting_point :
    strip hg 0 angleEquiv.symm (1,1)=Horizontal.upper g (PageBoundary.south g) := by
  apply Subtype.ext
  change (VerticalAnnuli.annuli g hg ((0,angleEquiv.symm 1),1)).val=_
  rw [clock_one,VerticalAnnuli.first_fiber]; rfl

private theorem map_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))
    {x y : X} (e : x=y) (p : Path x x) :
    onLoops f y (castGroup e (toLoop (.mk p)))=toLoop (.mk ((p.cast e.symm e.symm).map f.continuous)) := by
  subst y; rfl

private theorem path_traces {X : Type} [TopologicalSpace X] {x y : X} (e : x=y)
    (a : Path x x) (b : Path y y) (h : ∀ t, a t=b t) :
    castGroup e (toLoop (.mk a)) = toLoop (.mk b) := by
  subst y
  rw [show a=b from Path.ext (funext h)]; rfl

/-- The positive standard circle of the actual block, based by the projected
reference, is exactly the image of the increasing south turn on the upper
page. Both sides lie at the upper south point, with no residual conjugacy. -/
theorem main_core (b : Path ((1:Circle),(1:unitInterval)) (1,height 0)) :
    castGroup (starting_point hg)
      (rebase (b.map (strip hg 0 angleEquiv.symm).continuous)
        (toLoop (.mk (turn.map (coreCircle hg 0 angleEquiv.symm).continuous)))) =
    onLoops (Horizontal.upper g) (PageBoundary.south g) (SeamLongitudes.main g hg) := by
  let w : Loops Circle 1 := toLoop (.mk turn)
  let S:=strip hg 0 angleEquiv.symm
  change castGroup (starting_point hg) (rebase (b.map S.continuous) (onLoops (coreCircle hg 0 angleEquiv.symm) 1 w)) = _
  rw [slide]
  let p := (MainBoundaryTurn.onceAround g hg).map (valMap g).continuous
  change castGroup (starting_point hg) (toLoop (.mk (turn.map (S.comp (slice 1)).continuous))) =
    onLoops (Horizontal.upper g) _ (castGroup (rootSouth g) (toLoop (.mk p)))
  rw [map_cast]
  apply path_traces
  intro t
  apply Subtype.ext
  change (VerticalAnnuli.annuli g hg ((0,angleEquiv.symm (turn t)),1)).val =
    ((actual g).symm ((MainBoundaryTurn.onceAround g hg t).val,1)).val
  rw [clock_turn,MainBoundaryTurn.angle]; rfl

private def go (a b : unitInterval) : Path a b :=
  ⟨⟨Icc.convexComb a b,Icc.continuous_convexComb _ _⟩,Icc.convexComb_zero _ _,Icc.convexComb_one _ _⟩
private def axis (a b : ℝ) : Path (height a) (height b) where
  toFun t := height ((1-t.val)*a+t.val*b)
  continuous_toFun := by
    have h : Continuous height := (continuous_subtype_val.comp transverse.continuous).subtype_mk _
    apply h.comp; fun_prop
  source' := by simp
  target' := by simp

/-- In the coordinates of the complete marked annulus, follow the upper
access and cross to the positive cutoff. Return on the reversed axial
and angular connector used for the smooth source-slope basing. -/
def reference (d : ℝ) : Path ((1:Circle),(1:unitInterval)) (1,height 0) :=
  let z:=Path.refl (1:Circle)
  let a:=z.prod (go 1 (height (-d)))
  let cross:=z.prod (axis (-d) d)
  let back:=((PathConnectedSpace.somePath (1:Circle) 1).prod (Path.refl (height 0))).trans
    (z.prod (axis 0 d))
  (a.trans cross).trans back.symm

/-- The actual cutoff reference is allowed without choosing an additional
conjugacy at the end. -/
theorem main_reference (d : ℝ) :
    castGroup (starting_point hg)
      (rebase ((reference d).map (strip hg 0 angleEquiv.symm).continuous)
        (toLoop (.mk (turn.map (coreCircle hg 0 angleEquiv.symm).continuous)))) =
    onLoops (Horizontal.upper g) (PageBoundary.south g) (SeamLongitudes.main g hg) :=
  main_core hg (reference d)

end Southern

private def reflect (c : Clock) : Clock ≃ₜ Clock where
  toFun z := c-z
  invFun z := c-z
  left_inv x := sub_sub_self _ _
  right_inv x := sub_sub_self _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Reflect the clock at the southern zero to orient the first odd seam. -/
def reverseAngle := angleEquiv.symm.trans (reflect 0)

private theorem reversed (t : unitInterval) : reverseAngle (turn t)=((unitInterval.symm t).val:Clock) := by
  change (0:Clock)-angleEquiv.symm (turn t)=((1-t.val:ℝ):Clock)
  rw [clock_turn,AddCircle.coe_sub,AddCircle.coe_period]

theorem reverse_start {g : ℕ} (hg : 0<g) :
    strip hg 0 reverseAngle (1,1)=Horizontal.upper g (PageBoundary.south g) := by
  apply Subtype.ext
  change (VerticalAnnuli.annuli g hg ((0,reverseAngle 1),1)).val=_
  have h : reverseAngle 1=0 := by change (0:Clock)-angleEquiv.symm 1=0; rw [clock_one,sub_zero]
  rw [h,VerticalAnnuli.first_fiber]; rfl

/-- The signed first odd core uses the reflected angular coordinate at
south. An increasing physical circle turn now represents the inverse of
the previously marked south boundary in the page group. -/
theorem reverse_reference {g : ℕ} (hg : 0<g) (d : ℝ) :
    castGroup (reverse_start hg)
      (rebase ((reference d).map (strip hg 0 reverseAngle).continuous)
        (toLoop (.mk (turn.map (coreCircle hg 0 reverseAngle).continuous)))) =
    onLoops (Horizontal.upper g) (PageBoundary.south g) (SeamLongitudes.main g hg)⁻¹ := by
  let w : Loops Circle 1 := toLoop (.mk turn)
  let S:=strip hg 0 reverseAngle
  change castGroup (reverse_start hg) (rebase ((reference d).map S.continuous)
    (onLoops (coreCircle hg 0 reverseAngle) 1 w))=_
  rw [slide]
  let p := ((MainBoundaryTurn.onceAround g hg).symm).map (valMap g).continuous
  have reverse_class : (SeamLongitudes.main g hg)⁻¹=castGroup (rootSouth g) (toLoop (.mk p)) := by
    unfold SeamLongitudes.main
    rw [←map_inv]
    rfl
  rw [reverse_class,map_cast]
  apply path_traces (reverse_start hg) (turn.map (S.comp (slice 1)).continuous)
  intro t
  apply Subtype.ext
  change (VerticalAnnuli.annuli g hg ((0,reverseAngle (turn t)),1)).val =
    ((actual g).symm ((MainBoundaryTurn.onceAround g hg (unitInterval.symm t)).val,1)).val
  rw [reversed,MainBoundaryTurn.angle]; rfl

def oddAngle := angleEquiv.symm.trans (reflect ((1/2:ℝ):Clock))
private theorem angle_odd (t : unitInterval) : oddAngle (turn t)=((1/2-t.val:ℝ):Clock) := by
  change ((1/2:ℝ):Clock) - angleEquiv.symm (turn t)=_
  rw [clock_turn,AddCircle.coe_sub]

private theorem shown_circle (r : ℕ) (z : Clock) :
    VerticalAnnuli.boundary (2*r+1) (by omega) (VerticalAnnuli.second r,z)=PageGaps.oddCircle r z := by
  let v:=AddCircle.equivIco (1:ℝ) 0 z
  have v₁ : v.val<1 := by simpa using v.property.2
  let t : unitInterval:=⟨v.val,v.property.1,v₁.le⟩
  let i : ArcFibers.Index (2*r+1) := ⟨4*r+1,by omega⟩
  have sp : (2*r+1)%2=1 ∧ i.val+1=2*(2*r+1) := by dsimp [i]; omega
  have C : CircuitIndex.color (2*r+1) i=VerticalAnnuli.second r := by simp [CircuitIndex.color,sp,VerticalAnnuli.second]
  have P : phase (2*r+1) i t=t.val := by
    simp [phase,CircuitIndex.rank,CircuitIndex.special,sp,C,CircuitIndex.length,VerticalAnnuli.second]
  have e := equivalence_arc (2*r+1) (by omega) i t
  have ez : (t.val : Clock)=z := AddCircle.coe_equivIco
  rw [C,P,ez] at e
  rw [←e]
  change (PerimeterArcs.sideEquiv _).symm ((equivalence _ _).symm ((equivalence _ _) _))=_
  rw [Homeomorph.symm_apply_apply,PerimeterComponents.exceptional r t,Homeomorph.symm_apply_apply,←ez]
  exact (PageGaps.circleOf_at _ _ t v₁).symm

theorem odd_start (r : ℕ) : strip (show 0<2*r+1 by omega) (VerticalAnnuli.second r) oddAngle (1,1) =
    Horizontal.upper _ (OddAccess.q₂ r).val := by
  apply Subtype.ext
  change (VerticalAnnuli.annuli _ _ ((VerticalAnnuli.second r,oddAngle 1),1)).val=_
  rw [show oddAngle 1=((1/2:ℝ):Clock) by simpa using angle_odd 0,VerticalAnnuli.second_fiber]; rfl

private theorem odd_lap (r : ℕ) (d : ℝ) :
    castGroup (odd_start r)
      (rebase ((reference d).map (strip (show 0<2*r+1 by omega) (VerticalAnnuli.second r) oddAngle).continuous)
        (toLoop (.mk (turn.map (coreCircle (show 0<2*r+1 by omega) (VerticalAnnuli.second r) oddAngle).continuous)))) =
    onLoops (Horizontal.upper _) (OddAccess.q₂ r).val (toLoop (.mk (OddBoundaryWord.lap r))) := by
  let hg : 0<2*r+1 := by omega
  let i:=VerticalAnnuli.second r
  let w : Loops Circle 1 := toLoop (.mk turn)
  let S:=strip hg i oddAngle
  change castGroup (odd_start r) (rebase ((reference d).map S.continuous)
    (onLoops (coreCircle hg i oddAngle) 1 w))=_
  rw [slide]
  change castGroup (odd_start r) (toLoop (.mk (turn.map (S.comp (slice 1)).continuous)))=
    toLoop (.mk ((OddBoundaryWord.lap r).map (Horizontal.upper _).continuous))
  apply path_traces
  intro t
  apply Subtype.ext
  change ((actual _).symm ((VerticalAnnuli.boundary _ hg (i,oddAngle (turn t))).val,1)).val=
    ((actual _).symm (OddBoundaryWord.lap r t,1)).val
  rw [angle_odd,shown_circle,OddBoundaryWord.lap_angle]

private theorem exceptional_rebase (r : ℕ) : SeamLongitudes.exceptional r=
    rebase (OddAccess.beta r) (toLoop (.mk (OddBoundaryWord.lap r))) := by
  let a:=OddAccess.beta r
  let b:=OddBoundaryWord.lap r
  let p:=a.trans (b.trans a.symm)
  have h : SeamLongitudes.exceptional r=toLoop (.mk p) := by
    apply path_traces (rootSouth _) (OddBoundaryWord.basedLoop r) p
    intro t
    unfold OddBoundaryWord.basedLoop p
    rw [Path.trans_apply,Path.trans_apply]; split_ifs
    · exact OddBoundaryWord.access_formula r _
    · rw [Path.trans_apply,Path.trans_apply]; split_ifs
      · rfl
      · exact OddBoundaryWord.access_formula r _
  apply h.trans
  apply toPathClass_injective
  change (.mk p : Arrow _ _)=.mk a ▷ .mk b ▷ (.mk a : Arrow _ _).symm
  simp [p,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm]

/-- Based by the actual upper-page second access, the reflected and
half-turned parametrization realizes the manuscript's positive exceptional
boundary. -/
theorem exceptional_reference (r : ℕ) (d : ℝ) :
    rebase ((OddAccess.beta r).map (Horizontal.upper _).continuous) (castGroup (odd_start r)
      (rebase ((reference d).map (strip (show 0<2*r+1 by omega) (VerticalAnnuli.second r) oddAngle).continuous)
        (toLoop (.mk (turn.map (coreCircle (show 0<2*r+1 by omega) (VerticalAnnuli.second r) oddAngle).continuous))))) =
    onLoops (Horizontal.upper _) (PageBoundary.south _) (SeamLongitudes.exceptional r) := by
  rw [odd_lap,exceptional_rebase]
  exact (rebase_naturality _ _ _).symm



theorem exceptional_circle (r : ℕ) (z : Clock) :
    VerticalAnnuli.boundary (2*r+1) (by omega) (VerticalAnnuli.second r,z)=PageGaps.oddCircle r z :=
  shown_circle r z

theorem exceptional_access (r : ℕ) : SeamLongitudes.exceptional r=
    rebase (OddAccess.beta r) (toLoop (.mk (OddBoundaryWord.lap r))) := exceptional_rebase r

end EmbeddedSurfaces.Geometry.Seed.VerticalSourceCore
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalSourceCore.slide
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalSourceCore.main_core

#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalSourceCore.main_reference
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalSourceCore.exceptional_reference

#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalSourceCore.reverse_reference
