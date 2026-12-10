import EmbeddedSurfaces.Geometry.SeedVerticalAnnuli
import EmbeddedSurfaces.Geometry.SeedPageCommutators
/-! Lift the south circuit angle to a real path running from zero to one.
Thus the word computed in the polygon is the based word of one turn of
the embedded, marked first annulus. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.MainBoundaryTurn
open PageGaps PagePerimeter PageCircuit PageOrder PerimeterArcs BoundaryCircles CircuitIndex PolygonTransport
def heading (g : ℕ) (hg : 0<g) : C(ℝ,Side g) :=
  (VerticalAnnuli.boundary g hg : C(_,_)).comp
    ((ContinuousMap.const ℝ (0:Color g)).prodMk ⟨_,AddCircle.continuous_mk' (1:ℝ)⟩)

private structure Lift {X : Type} [TopologicalSpace X] (f : C(ℝ,X)) {x y : X}
    (q : Path x y) (a b : ℝ) where
  run : Path a b
  along : ∀ t, f (run t)=q t

namespace Lift
variable {X : Type} [TopologicalSpace X] {f : C(ℝ,X)} {x y z x' y' : X} {a b c a' b' : ℝ}
    {p : Path x y} {q : Path y z} {v : Path x' y'}
private def append (L : Lift f p a b) (M : Lift f q b c) : Lift f (p.trans q) a c where
  run := L.run.trans M.run
  along t := by simp only [Path.trans_apply]; split_ifs <;> first | exact L.along _ | exact M.along _
private def congr (L : Lift f p a b) (start : a'=a) (finish : b'=b) (h : ∀t, p t=v t) :
    Lift f v a' b' where
  run := L.run.cast start finish
  along t := (L.along t).trans (h t)
end Lift
private def tick (g n : ℕ) := (n:ℝ)/(length g 0:ℝ)
private def edgeReal (g n : ℕ) : Path (tick g n) (tick g (n+1)) where
  toFun t := ((n:ℝ)+t.val)/(length g 0:ℝ)
  continuous_toFun := by fun_prop
  source' := by simp [tick]
  target' := by simp [tick]

private def edge (g : ℕ) (hg : 0<g) (i : ArcFibers.Index g)
    (C : color g i = 0) (n : ℕ) (R : rank g i=n) :
    Lift (heading g hg) (intervalEdge g hg i).path (tick g n) (tick g (n+1)) where
  run := edgeReal g n
  along t := by
    have e := equivalence_arc g hg i t
    change (VerticalAnnuli.boundary g hg).symm ((intervalEdge g hg i).path t)=_ at e
    change (VerticalAnnuli.boundary g hg) (0,((edgeReal g n t : ℝ) : Clock))=_
    apply (VerticalAnnuli.boundary g hg).symm.injective
    rw [Homeomorph.symm_apply_apply,e,C]
    congr 2
    simp [phase,C,R,edgeReal]

private def beginLift (g : ℕ) (hg : 0<g) : Lift (heading g hg) (beginPath g hg) (tick g 0) (tick g 1) := by
  have ne : ¬(g%2=1 ∧ (0:ℕ)+1=2*g) := by omega
  apply (edge g hg 0 (by simp [color,ne]) 0 (by simp [rank,special,ne,hg.ne',first])).congr rfl rfl
  intro t; apply Subtype.ext
  change Quotient.mk _ (rim (Edge.slide (lo g 0) (hi g 0) t))=Quotient.mk _ (rim (Edge.slide (-3) (left g 0) t))
  simp [lo,hi,hg.ne']

private def nextLift (g : ℕ) (hg : 0<g) (n : ℕ) (hn : n+1<count g) :
    Lift (heading g hg) (nextPath n hn) (tick g (n+1)) (tick g (n+2)) := by
  let k:=mate g (visit g n)+1
  have e : k=visit g (n+1) := advance hn
  have B : k<2*g := e ▸ visit_lt hn
  have neq : ¬(g%2=1 ∧ k+1=2*g) := by
    have H := (covers B).mp ⟨n+1,hn,e.symm⟩; omega
  let i : ArcFibers.Index g := ⟨k,by omega⟩
  have C:color g i=0 := by simp [color,i,neq]
  have R:rank g i=n+1 := by
    have x : rank g i=visit g k := by simp [rank,special,i,neq,B.ne]
    rw [x,e]; unfold visit; split_ifs <;> omega
  apply (edge g hg i C (n+1) R).congr rfl rfl
  intro t; apply Subtype.ext
  change Quotient.mk _ (rim (Edge.slide (lo g k) (hi g k) t))=Quotient.mk _ (rim
    (Edge.slide (right g (mate g (visit g n))) (left g k) t))
  simp [lo,hi,B.ne,k]

private def prefixLift (g : ℕ) (hg : 0<g) (n : ℕ) (hn : n<count g) :
    Lift (heading g hg) (toVisit g hg n hn) (tick g 0) (tick g (n+1)) :=
  match n with
  | 0 => (beginLift g hg).congr rfl rfl fun _ => rfl
  | n+1 => (prefixLift g hg n (by omega)).append (nextLift g hg n hn)

private def endLift (g : ℕ) (hg : 0<g) (n : ℕ) (hn : n+1=count g) :
    Lift (heading g hg) (lastPath n hn) (tick g (n+1)) (tick g (count g+1)) := by
  let i : ArcFibers.Index g:=⟨2*g,by omega⟩
  have ne : ¬(g%2=1 ∧ 2*g+1=2*g) := by omega
  apply (edge g hg i (by simp [i,color,ne]) (count g) (by simp [i,rank,special,ne])).congr (congrArg (tick g) hn) rfl
  intro t; apply Subtype.ext
  change Quotient.mk _ (rim (Edge.slide (lo g (2*g)) (hi g (2*g)) t))=Quotient.mk _ (rim
    (Edge.slide (right g (mate g (visit g n))) 5 t))
  have E : 2*g-1=mate g (visit g n) := by have := last hn; omega
  simp [lo,hi,hg.ne',E]

private def fullLift (g : ℕ) (hg : 0<g) : Lift (heading g hg) (loop g hg) 0 1 := by
  let n:=count g-1
  have hn : n<count g := by have := count_pos hg; dsimp [n]; omega
  have e : n+1=count g := by dsimp [n]; omega
  apply ((prefixLift g hg n hn).append (endLift g hg n e)).congr (by simp [tick]) _ (fun _=>rfl)
  have pos := CircuitIndex.positive g (0:Color g)
  simp [tick,length,Nat.cast_add,Nat.cast_one]
  exact (div_self (by positivity : (count g:ℝ)+1≠0)).symm

private theorem at_zero (g : ℕ) (hg : 0<g) : south g hg = heading g hg 0 := by
  let L:=fullLift g hg
  exact (loop g hg).source.symm.trans ((L.along 0).symm.trans (congrArg (heading g hg) L.run.source))
private theorem at_one (g : ℕ) (hg : 0<g) : south g hg = heading g hg 1 := by
  let L:=fullLift g hg
  exact (loop g hg).target.symm.trans ((L.along 1).symm.trans (congrArg (heading g hg) L.run.target))

private def unitPath : Path (0:ℝ) 1 := ⟨⟨Subtype.val,continuous_subtype_val⟩,rfl,rfl⟩
def onceAround (g : ℕ) (hg : 0<g) : Path (south g hg) (south g hg) :=
  (unitPath.map (heading g hg).continuous).cast (at_zero g hg) (at_one g hg)

theorem angle (g : ℕ) (hg : 0<g) (s : unitInterval) :
    onceAround g hg s = VerticalAnnuli.boundary g hg (0,(s.val : Clock)) := rfl

theorem sameClass (g : ℕ) (hg : 0<g) :
    (.mk (onceAround g hg) : Arrow _ _)=.mk (loop g hg) := by
  let L:=fullLift g hg
  let f:=heading g hg
  have A : (L.run.map f.continuous).cast (at_zero g hg) (at_one g hg)=loop g hg := Path.ext (funext L.along)
  have B : (.mk unitPath : Arrow _ _)=.mk L.run := Subsingleton.elim ..
  calc _ = ((.mk unitPath : Arrow _ _).map f).cast (at_zero g hg) (at_one g hg) := rfl
       _ = ((.mk L.run : Arrow _ _).map f).cast (at_zero g hg) (at_one g hg) := by rw [B]
       _ = _ := congrArg Path.Homotopic.Quotient.mk A

end EmbeddedSurfaces.Geometry.Seed.MainBoundaryTurn
#print axioms EmbeddedSurfaces.Geometry.Seed.MainBoundaryTurn.sameClass
