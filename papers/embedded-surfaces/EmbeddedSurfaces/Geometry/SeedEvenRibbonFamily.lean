import EmbeddedSurfaces.Geometry.SeedEvenRibbonLines

/-! A closed parameterized family of the even two-chord circuits. Taking
paths in the function space keeps the four edge gluings continuous for
all transverse displacements at once. -/
noncomputable section
open Set Function Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace EmbeddedSurfaces.Geometry.Seed.EvenRibbon
open ProductMarking HeightBall FirstChords PolygonTransport EvenFirstCircuit EvenSimpleCircuit PageBoundary
attribute [local irreducible] ProductMarking.actual Seed.surface Seed.level
variable {g : ℕ}
def page (g : ℕ) (h : Bool) : C(Page g,surface g) := if h then Horizontal.upper g else Horizontal.lower g
def disk (i j : Fin g) (h : Bool) := if h then i else j

def foot (h b : Bool) : C(unitInterval,surface g) := (page g h).comp ((southMap g).comp ⟨endpoint g b,end_cont b⟩)
def pivot (i j : Fin g) (h : Bool) : C(unitInterval,surface g) :=
  (page g h).comp ((quotient g).comp ((port (disk i j h) false).comp ⟨bankTime,bank_cont⟩))
def armPath (i j : Fin g) (h b : Bool) : Path (foot (g:=g) h b) (pivot i j h) where
  toContinuousMap := ((page g h).comp ((quotient g).comp ⟨fun q : unitInterval×unitInterval => line (disk i j h) b q.1 q.2,line_cont (disk i j h) b⟩)).curry
  source' := by apply ContinuousMap.ext; intro s; exact congrArg (fun z => page g h (quotient g z)) (line_zero _ _ _)
  target' := by
    apply ContinuousMap.ext; intro s
    change page g h (quotient g (line _ _ 1 s))=_
    rw [line_one]; apply congrArg (page g h)
    cases b
    · rfl
    · exact (identified _ false _).symm
def sidePath (b : Bool) : Path (foot (g:=g) true b) (foot false b) where
  toContinuousMap := ((⟨fun q => height g (q.1,endpoint g b q.2),
    (height g).continuous.comp (continuous_fst.prodMk ((end_cont b).comp continuous_snd))⟩ :
    C(unitInterval×unitInterval,surface g))).curry
  source' := by apply ContinuousMap.ext; intro s; exact (height g).map_zero_left _
  target' := by apply ContinuousMap.ext; intro s; exact (height g).map_one_left _

def tour (i j : Fin g) : Path (foot (g:=g) true false) (foot (g:=g) true false) :=
  (((armPath i j true false).trans (armPath i j true true).symm).trans (sidePath true)).trans
    ((sidePath false).trans (((armPath i j false true).trans (armPath i j false false).symm).symm)).symm

def family (i j : Fin g) : C(Circle,C(unitInterval,surface g)) :=
  (FourEdgeCircle.turn (tour i j)).comp (RimIncidence.angleEquiv.symm : C(Circle,AddCircle (1:ℝ)))
def annulus (i j : Fin g) : C(Circle×unitInterval,surface g) := (family i j).uncurry

def bank (i j : Fin g) (h b : Bool) (t : unitInterval) : C(unitInterval,surface g) := armPath i j h b t
def side (b : Bool) (t : unitInterval) : C(unitInterval,surface g) := sidePath (g:=g) b t
theorem family_range (i j : Fin g) :
    range (family i j) = (⋃ (h : Bool) (b : Bool),range (bank i j h b)) ∪ ⋃ (b : Bool),range (side (g:=g) b) := by
  have same : range (family i j)=range (tour i j) := by
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      let h:=RimIncidence.angleEquiv.symm z
      let q:=AddCircle.equivIco (1:ℝ) 0 h
      let t : unitInterval:=⟨q.val,q.2.1,by simpa [q] using q.2.2.le⟩
      have e : (t.val : AddCircle (1:ℝ))=h := AddCircle.coe_equivIco (p:=(1:ℝ)) (a:=0) (y:=h)
      exact ⟨t,(FourEdgeCircle.turn_at (tour i j) t).symm.trans (congrArg (FourEdgeCircle.turn _) e)⟩
    · rintro _ ⟨t,rfl⟩
      refine ⟨RimIncidence.angleEquiv (t.val : AddCircle (1:ℝ)),?_⟩
      change FourEdgeCircle.turn (tour i j) (RimIncidence.angleEquiv.symm (RimIncidence.angleEquiv _))=_
      rw [Homeomorph.symm_apply_apply,FourEdgeCircle.turn_at]
  rw [same]
  simp only [tour,Path.trans_range,Path.symm_range]
  ext f
  simp only [mem_union,mem_iUnion,Bool.exists_bool,bank,side]
  change (((_ ∨ _) ∨ _) ∨ (_ ∨ (_ ∨ _))) ↔ ((_ ∨ _) ∨ (_ ∨ _)) ∨ (_ ∨ _)
  exact (show ∀ a b c d e f : Prop, (((a∨b)∨c)∨(d∨(e∨f))) ↔ ((f∨e)∨(a∨b))∨(d∨c) by tauto) _ _ _ _ _ _

theorem center_at (i j : Fin g) (z : Circle) :
    annulus i j (z,half)=curve (center false) (center true) i j z := by
  let h:=RimIncidence.angleEquiv.symm z
  let q:=AddCircle.equivIco (1:ℝ) 0 h
  let t : unitInterval:=⟨q.val,q.2.1,by simpa [q] using q.2.2.le⟩
  have e : (t.val : AddCircle (1:ℝ))=h := AddCircle.coe_equivIco (p:=(1:ℝ)) (a:=0) (y:=h)
  change FourEdgeCircle.turn (tour i j) h half=FourEdgeCircle.turn (freeLoop _ _ _ _) h
  rw [← e,FourEdgeCircle.turn_at,FourEdgeCircle.turn_at]
  have join {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {f : U → V} {a b c : U} {a' b' c' : V}
      (p : Path a b) (q : Path b c) (p' : Path a' b') (q' : Path b' c')
      (ep : ∀t,f (p t)=p' t) (eq : ∀t,f (q t)=q' t) (t : unitInterval) : f (p.trans q t)=p'.trans q' t := by
    rw [Path.trans_apply,Path.trans_apply]; split_ifs <;> first | apply ep | apply eq
  have rev {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {f : U → V} {a b : U} {a' b' : V}
      (p : Path a b) (p' : Path a' b') (ep : ∀t,f (p t)=p' t) (t : unitInterval) : f (p.symm t)=p'.symm t :=
    ep (unitInterval.symm t)
  have arm (h b : Bool) (t : unitInterval) : armPath i j h b t half=page g h (leg (center b) (disk i j h) b t) :=
    congrArg (fun w => page g h (quotient g w)) (line_half _ _ _)
  have sid (b : Bool) (t : unitInterval) : sidePath (g:=g) b t half=(height g).evalAt (center b) t :=
    congrArg (fun s => height g (t,s)) (end_half b)
  have chord (h b : Bool) (t : unitInterval) :
      (armPath i j h b).trans (armPath i j h (!b)).symm t half=page g h (arc (center b) (center (!b)) (disk i j h) b t) := by
    change _=page g h ((_root_.Path.trans _ _) t)
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs <;> first | apply arm | exact arm _ _ (unitInterval.symm _)
  unfold tour freeLoop upperArm lowerArm
  apply join (f:=fun p : C(unitInterval,surface g) => p half) _ _ _ _ _ _ t
  · intro t; exact join (f:=fun f : C(unitInterval,surface g) => f half) _ _ _ _ (chord true false) (sid true) t
  · intro t
    refine join (f:=fun f : C(unitInterval,surface g) => f half) _ _ _ _ (sid false) ?_ (unitInterval.symm t)
    intro u; exact chord false true (unitInterval.symm u)
end EmbeddedSurfaces.Geometry.Seed.EvenRibbon
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenRibbon.center_at
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenRibbon.family_range
