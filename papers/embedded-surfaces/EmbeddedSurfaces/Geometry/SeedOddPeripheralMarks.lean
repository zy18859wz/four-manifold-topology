import EmbeddedSurfaces.Geometry.SeedPrimitivePeripheral
import EmbeddedSurfaces.Geometry.SeedVerticalSourceCore
import EmbeddedSurfaces.Algebra.SignedCyclicRange
import EmbeddedSurfaces.Geometry.SeedOddSeamOrder

/-! Signed coordinates on the two physical odd boundary subgroups. The
exceptional HNN access and the polygonal access need not be homotopic. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Topology Function OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.OddPeripheralMarks
open PageCover PageBoundary ProductMarking BoundaryCircles RimIncidence Rim.RoofStep HorizontalBank
attribute [local irreducible] ProductMarking.actual
private instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
private instance : ContractibleSpace Middle := (convex_Ioo ..).contractibleSpace ⟨1/2,by constructor <;> norm_num⟩
private def mid : Middle := ⟨1/2,by constructor <;> norm_num⟩
variable {X : Type} [TopologicalSpace X]
private def wind (A : X ≃ₜ Clock × Middle) (x : X) : Loops X x ≃* Zc := by
  let q:=A x
  let π : Loops Clock q.1 × Loops Middle q.2 ≃* Loops Clock q.1 :=
    MulEquiv.ofBijective (MonoidHom.fst ..) ⟨fun _ _ h => Prod.ext h (Subsingleton.elim _ _),fun y => ⟨(y,1),rfl⟩⟩
  exact (((loopEquiv A.toHomotopyEquiv x).trans (product q.1 q.2)).trans π).trans
    ((AddCircle.windingNumberIso _).op.trans MulOpposite.opMulEquiv.symm)
private def inflect : Zc ≃* Zc where
  toFun z:=z⁻¹
  invFun z:=z⁻¹
  left_inv:=inv_inv
  right_inv:=inv_inv
  map_mul' _ _:=mul_inv_rev _ _ |>.trans (mul_comm ..)

private def atAngle (A : X ≃ₜ Clock × Middle) (θ : ℝ) := A.symm ((θ:Clock),mid)
private def turn (A : X ≃ₜ Clock × Middle) (θ : ℝ) : Path (atAngle A θ) (atAngle A θ) where
  toFun t:=A.symm (((θ-t.val:ℝ):Clock),mid)
  continuous_toFun:=by fun_prop
  source':=by simp [atAngle]
  target':=by simp [atAngle,AddCircle.coe_period]

private theorem turn_wind (A : X ≃ₜ Clock × Middle) (θ : ℝ) :
    wind A _ (toLoop (.mk (turn A θ)))=.ofAdd (-1) := by
  let γ:=((turn A θ).map A.continuous).map continuous_fst
  let f : C(unitInterval,ℝ):=⟨fun t => θ-t.val,by fun_prop⟩
  have H : (fun t:ℝ => (t:Clock)) ∘ f=γ :=
    funext fun t => (congrArg Prod.fst (A.apply_symm_apply (((θ-t.val:ℝ):Clock),mid))).symm
  change AddCircle.windingNumber (.of (.mk γ))= -1
  exact_mod_cast (show (AddCircle.windingNumber (.of (.mk γ)):ℝ)= -1 by
    rw [AddCircle.windingNumber_eq_div γ f H]; simp [f])

private def edgeAt (A : X ≃ₜ Clock × Middle) {x : X} (θ : ℝ) (access : Path x (atAngle A θ)) :
    Zc ≃* Loops X x := (inflect.trans (wind A _).symm).trans (rebase access)

private theorem edgeAt_one (A : X ≃ₜ Clock × Middle) {x : X} (θ : ℝ) (a : Path x (atAngle A θ)) :
    edgeAt A θ a (.ofAdd 1)=rebase a (toLoop (.mk (turn A θ))) := by
  apply congrArg (rebase a)
  exact (wind A _).symm_apply_eq.mpr (turn_wind A θ).symm

variable (r : ℕ)
local notation "g" => 2*r+1
local notation "D" => oddRegions r
local notation "P" => cover D
private abbrev A (j : Bool) := annulus (oddCoordinates r) j
private abbrev proj (j : Bool) : C((P).E () j,Page g) := ⟨fun x => x.val.val.1,by fun_prop⟩
private def tag : Bool → CircuitIndex.Color g
  | false=>0
  | true=>VerticalAnnuli.second r

private theorem sou : equivalence g (by omega) (southPoint g)=(0,0) := by
  let E:=equivalence g (by omega)
  let s:=E.symm (0,0)
  have es : (actual g).symm (s.val,0)=(actual g).symm (south g,0) := Subtype.ext (VerticalAnnuli.first_fiber g (by omega) 0)
  have h : s=southPoint g := Subtype.ext (congrArg Prod.fst ((actual g).symm.injective es))
  exact (congrArg E h.symm).trans (E.apply_symm_apply _)

private theorem slot (j : Bool) (z : Clock) : (oddCoordinates r).symm (j,z)=
    (equivalence g (by omega)).symm (tag r j,z) := by
  let E:=equivalence g (by omega)
  let q : CircuitIndex.Color g ≃ Bool := (finCongr (by omega)).trans finTwoEquiv
  apply (oddCoordinates r).symm_apply_eq.mpr
  change (j,z)=(Equiv.swap (q (E (southPoint g)).1) false (q (E (E.symm (tag r j,z))).1),(E (E.symm (tag r j,z))).2)
  rw [show E (southPoint g)=(0,0) from sou r,E.apply_symm_apply]
  have hz : q 0=false := rfl
  rw [show q ((0,0):CircuitIndex.Color g × Clock).1=false from hz,Equiv.swap_self]
  cases j <;> rfl

private theorem fiber (j : Bool) (z : Clock) :
    proj r j ((A r j).symm (z,mid))=(VerticalAnnuli.boundary g (by omega) (tag r j,z)).val :=
  congrArg Subtype.val (slot r j z)

private def loop_correction {Y : Type} [TopologicalSpace Y] {x y : Y} (a b : Path x y) : Loops Y x :=
  toLoop ((.mk a : Arrow x y) ▷ (.mk b : Arrow x y).symm)
private theorem correction {Y : Type} [TopologicalSpace Y] {x y : Y} (a b : Path x y) (k : Loops Y y) :
    rebase a k=MulAut.conj (loop_correction a b) (rebase b k) := by
  apply toPathClass_injective
  simp [rebase,Rim.DisjointMeridian.atStart,loop_correction,MulAut.conj_apply,Path.Homotopic.Quotient.trans_assoc]


private abbrev root (j : Bool) := (P).overlapBasepoint () j
private def joined (j : Bool) (θ : ℝ) (b : Path (root r j) (atAngle (A r j) θ)) :=
  (rootPath D j).trans (b.map (proj r j).continuous)
private theorem placement (j : Bool) (θ : ℝ) (b : Path (root r j) (atAngle (A r j) θ)) :
    peripheral D j (edgeAt (A r j) θ b (.ofAdd 1))=
      rebase (joined r j θ b) (toLoop (.mk ((turn (A r j) θ).map (proj r j).continuous))) := by
  rw [edgeAt_one]
  let f:=proj r j
  let w:=toLoop (Path.Homotopic.Quotient.mk (turn (A r j) θ))
  exact (rebase_mapBased (f:=f) (x:=root r j) (rootPath D j) (rebase b w)).symm.trans
    ((congrArg (rebase (rootPath D j)) (rebase_naturality f b w)).trans
      (old_follow (rootPath D j) (b.map f.continuous) (onLoops f _ w)))

private theorem preferred_root : ((D).point false).val=south g := by
  have h : ((D).point (D).preferred).val=south g := circle_preferred_point (oddCoordinates r)
  rwa [odd_preferred r] at h

private theorem main_corner : atAngle (A r false) 0=root r false := by
  apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  swap; · rfl
  change proj r false ((A r false).symm (((0:ℝ):Clock),mid))=((D).point false).val
  rw [fiber,preferred_root]
  change ((equivalence g (by omega)).symm (0,((0:ℝ):Clock))).val=(southPoint g).val
  rw [show ((0:ℝ):Clock)=0 by simp,←sou r,Homeomorph.symm_apply_apply]

private def preferredAccess : Path (root r false) (atAngle (A r false) 0) :=
  (Path.refl _).cast rfl (main_corner r)
private theorem access_constant (t : unitInterval) : joined r false 0 (preferredAccess r) t=south g := by
  unfold joined; rw [Path.trans_apply]; split_ifs
  · unfold rootPath; rw [dite_eq_left (preferred_root r).symm]; rfl
  · exact preferred_root r

private theorem constant_compare {Y : Type} [TopologicalSpace Y] {x y z : Y} (e : z=x)
    (a : Path x y) (h : ∀ t,a t=x) (p : Path y y) (q : Path z z) (hq : ∀ t,p t=q t) :
    rebase a (toLoop (.mk p))=castGroup e (toLoop (.mk q)) := by
  subst z
  have eqn : y=x := by simpa using h 1
  subst y
  rw [show a=Path.refl x from Path.ext (funext h),show p=q from Path.ext (funext hq)]
  apply toPathClass_injective
  change (.refl x : Arrow x x) ▷ toPathClass (toLoop (.mk q)) ▷ (.refl x : Arrow x x)=_
  simp [castGroup]

private abbrev mainEdge := edgeAt (A r false) 0 (preferredAccess r)
private theorem main_turn :
    peripheral D false (mainEdge r (.ofAdd 1))=(SeamLongitudes.main g (by omega))⁻¹ := by
  rw [show peripheral D false (mainEdge r (.ofAdd 1))=_ from placement r false 0 (preferredAccess r)]
  let q:=((MainBoundaryTurn.onceAround g (by omega)).symm).map (PolygonTransport.valMap g).continuous
  have rev : (SeamLongitudes.main g (by omega))⁻¹=castGroup (rootSouth g) (toLoop (.mk q)) := by
    unfold SeamLongitudes.main; rw [←map_inv]; rfl
  rw [rev]
  apply constant_compare (rootSouth g) _ (access_constant r)
  intro t
  change proj r false ((A r false).symm ((((0:ℝ)-t.val:ℝ):Clock),mid))=
    (MainBoundaryTurn.onceAround g (by omega) (unitInterval.symm t)).val
  rw [fiber,MainBoundaryTurn.angle]
  have ht : (((0:ℝ)-t.val:ℝ):Clock)=((unitInterval.symm t).val:Clock) := by
    change _=((1-t.val:ℝ):Clock)
    simp [AddCircle.coe_period]
  rw [ht]; rfl

private def across : Path (root r true) (atAngle (A r true) (1/2)) :=
  PathConnectedSpace.somePath _ _
private abbrev otherEdge := edgeAt (A r true) (1/2) (across r)

private theorem other_lap (t : unitInterval) :
    ((turn (A r true) (1/2)).map (proj r true).continuous) t=OddBoundaryWord.lap r t := by
  change proj r true ((A r true).symm (((1/2-t.val:ℝ):Clock),mid))=_
  rw [fiber,OddBoundaryWord.lap_angle]
  exact congrArg Subtype.val (VerticalSourceCore.exceptional_circle r _)

private theorem other_corner : proj r true (atAngle (A r true) (1/2))=(OddAccess.q₂ r).val := by
  simpa only [Path.source] using other_lap r 0

/-- The van Kampen access continues inside the second annulus to the physical
midpoint of the exceptional boundary edge. -/
def exceptionalAccess : Path (south g) (OddAccess.q₂ r).val :=
  (joined r true (1/2) (across r)).cast rfl (other_corner r).symm

/-- Difference loop from the van Kampen access to the polygonal path β. -/
def correctionLoop : Loops (Page g) (south g) :=
  loop_correction (exceptionalAccess r) (OddAccess.beta r)

private theorem compare_cast {Y : Type} [TopologicalSpace Y] {x y z : Y} (e : y=z)
    (a : Path x y) (p : Path y y) (q : Path z z) (hq : ∀ t,p t=q t) :
    rebase a (toLoop (.mk p))=rebase (a.cast rfl e.symm) (toLoop (.mk q)) := by
  subst z; rw [show p=q from Path.ext (funext hq)]; rfl

private theorem other_turn :
    peripheral D true (otherEdge r (.ofAdd 1))=MulAut.conj (correctionLoop r) (SeamLongitudes.exceptional r) := by
  rw [show peripheral D true (otherEdge r (.ofAdd 1))=_ from placement r true (1/2) (across r)]
  rw [compare_cast (other_corner r) _ _ _ (other_lap r),VerticalSourceCore.exceptional_access]
  exact correction _ _ _


/-- Integral coordinate on the main peripheral range, with the odd orientation. -/
def mainIso : Zc ≃* (peripheral D false).range :=
  SignedCyclicRange.signedRange _ (mainEdge r) _ (main_turn r) (OddSeamOrder.infinite_main r)

theorem main_generator : (mainIso r (.ofAdd 1)).val=(SeamLongitudes.main g (by omega))⁻¹ :=
  main_turn r

/-- Integral coordinate on the exceptional peripheral range, using its actual
cover access. The based polygonal word is conjugated by the difference loop. -/
def otherIso : Zc ≃* (peripheral D true).range := by
  let f:=MulAut.conj (correctionLoop r)
  have hi : ¬IsOfFinOrder (f (SeamLongitudes.exceptional r)) :=
    fun h => OddSeamOrder.infinite_other r ((Function.Injective.isOfFinOrder_iff (f:=f.toMonoidHom) f.injective).mp h)
  exact SignedCyclicRange.signedRange _ (otherEdge r) _ (other_turn r) hi

theorem other_generator : (otherIso r (.ofAdd 1)).val=
    MulAut.conj (correctionLoop r) (SeamLongitudes.exceptional r) := other_turn r

open VerticalSourceCore VerticalTopologicalBlock in
theorem main_reference (d : ℝ) :
    castGroup (reverse_start (show 0<g by omega))
      (rebase ((reference d).map (strip (show 0<g by omega) 0 reverseAngle).continuous)
        (toLoop (.mk (Rim.Cutoff.turn.map (coreCircle (show 0<g by omega) 0 reverseAngle).continuous)))) =
    onLoops (Horizontal.upper g) (south g) (mainIso r (.ofAdd 1)).val := by
  rw [main_generator]; exact reverse_reference _ d

open VerticalSourceCore VerticalTopologicalBlock in
theorem other_reference (d : ℝ) :
    rebase ((exceptionalAccess r).map (Horizontal.upper g).continuous)
      (castGroup (odd_start r)
        (rebase ((reference d).map (strip (show 0<g by omega) (VerticalAnnuli.second r) oddAngle).continuous)
          (toLoop (.mk (Rim.Cutoff.turn.map (coreCircle (show 0<g by omega) (VerticalAnnuli.second r) oddAngle).continuous))))) =
    onLoops (Horizontal.upper g) (south g) (otherIso r (.ofAdd 1)).val := by
  let f:=Horizontal.upper g
  let a:=OddAccess.beta r
  let w:=toLoop (Path.Homotopic.Quotient.mk (OddBoundaryWord.lap r))
  have e:=VerticalSourceCore.exceptional_reference r d
  rw [VerticalSourceCore.exceptional_access, rebase_naturality] at e
  have plus := (rebase (a.map f.continuous)).injective e
  rw [plus,other_generator,VerticalSourceCore.exceptional_access]
  exact (rebase_naturality f (exceptionalAccess r) w).symm.trans
    (congrArg (onLoops f (south g)) (correction (exceptionalAccess r) a w))

/-- At this point of the van Kampen overlap the angular coordinate is the
midpoint used by the manuscript's exceptional access. -/
def exceptionalPoint : (P).E () true := atAngle (A r true) (1/2)

def exceptionalPath : Path ((P).overlapBasepoint () true) (exceptionalPoint r) := across r

theorem exceptionalPoint_eq : (exceptionalPoint r).val.val.1=(OddAccess.q₂ r).val :=
  other_corner r

theorem exceptionalAccess_eq : exceptionalAccess r=
    ((rootPath D true).trans ((exceptionalPath r).map
      (by fun_prop : Continuous fun x : (P).E () true => x.val.val.1))).cast rfl (exceptionalPoint_eq r).symm := rfl

end EmbeddedSurfaces.Geometry.Seed.OddPeripheralMarks
#print axioms EmbeddedSurfaces.Geometry.Seed.OddPeripheralMarks.main_generator
#print axioms EmbeddedSurfaces.Geometry.Seed.OddPeripheralMarks.other_generator
#print axioms EmbeddedSurfaces.Geometry.Seed.OddPeripheralMarks.main_reference
#print axioms EmbeddedSurfaces.Geometry.Seed.OddPeripheralMarks.other_reference
#print axioms EmbeddedSurfaces.Geometry.Seed.OddPeripheralMarks.exceptionalAccess_eq
