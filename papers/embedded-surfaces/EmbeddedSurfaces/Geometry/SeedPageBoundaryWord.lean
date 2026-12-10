import EmbeddedSurfaces.Geometry.SeedPolygonTransport
/-! The word read by the actual south circuit in the based fundamental
group of the marked page. Each factor is a switch of disk representative,
and all ordinary free boundary arcs lift into the polygon. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.PageBoundaryWord
open ProductMarking PagePerimeter PageOrder PageCircuit PolygonTransport
variable {g : ℕ}
def switch (k : ℕ) (h : k<2*g) : GroupAt g :=
  bankJump g (rim (left g k)) (rim (right g (mate g k))) (congrArg Subtype.val (paired k h))

private theorem jump_congr {x y X Y : HeightBall.Square} (a : x=X) (b : y=Y)
    (d : quotient g x=quotient g y) (e : quotient g X=quotient g Y) :
    bankJump g x y d=bankJump g X Y e := by subst X; subst Y; rfl

theorem switch_slot (i : Fin g) (b : Bool) :
    switch (slot i b) (slot_lt i b) = if b then (generator i)⁻¹ else generator i := by
  refine Eq.trans ?_ (generator_signed i b (PageGaps.leftParam b))
  apply jump_congr (left_port i b)
  rw [mate_slot,right_port]
  simp [PageGaps.rightParam]

def countWord (g : ℕ) (n : ℕ) (hn : n≤count g) : GroupAt g :=
  match n with
  | 0 => 1
  | i+1 => countWord g i (by omega) * switch (visit g i) (visit_lt (by omega))

private def entry (g n : ℕ) := rim (left g (visit g n))
private def traceTo (g : ℕ) (hg : 0<g) (n : ℕ) (hn : n<count g) : GroupAt g :=
  gauge (whisker g (rim (-3))) (pathClass (toVisit g hg n hn)) (whisker g (entry g n))

private theorem start_word (g : ℕ) (hg : 0<g) :
    traceTo g hg 0 (count_pos hg)=1 := by
  unfold traceTo
  unfold toVisit
  rw [pathClass_cast]
  have eqn : entry g 0 = rim (left g 0) := by simp [entry,first]
  have J : jump (whisker g (rim (left g 0))) (whisker g (entry g 0)) (congrArg (quotient g) eqn.symm)=1 :=
    same g eqn.symm
  rw [gauge_cast (whisker g (rim (-3))) (whisker g (rim (left g 0))),jump_refl,J]
  simpa only [one_mul,mul_one,beginPath] using edge_gauge (initial g hg)

private theorem next_word (g n : ℕ) (h : n+1<count g) :
    gauge (whisker g (entry g n)) (pathClass (nextPath n h)) (whisker g (entry g (n+1))) =
      switch (visit g n) (visit_lt (by omega)) := by
  let k:=mate g (visit g n)
  have hk : k+1<2*g := (advance h) ▸ visit_lt h
  let E:=gapEdge hk
  have eqn : rim (left g (k+1))=entry g (n+1) := congrArg (fun a => rim (left g a)) (advance h)
  unfold nextPath
  rw [pathClass_cast,gauge_cast (whisker g (rim (right g k))) (whisker g (rim (left g (k+1))))]
  have singleton : jump (whisker g (rim (left g (k+1)))) (whisker g (entry g (n+1))) (congrArg (quotient g) eqn)=1 :=
    same g eqn
  have arc_one : gauge (whisker g (rim (right g k))) (pathClass (between k hk))
      (whisker g (rim (left g (k+1))))=1 := edge_gauge E
  rw [arc_one,singleton,mul_one,mul_one]
  rfl

private theorem trace_word (g : ℕ) (hg : 0<g) (n : ℕ) (h : n<count g) :
    traceTo g hg n h=countWord g n h.le := by
  induction n with
  | zero => exact start_word g hg
  | succ n ih =>
    change gauge (whisker g (rim (-3)))
      (pathClass ((toVisit g hg n (by omega)).trans (nextPath n h))) (whisker g (entry g (n+1)))=_
    rw [pathClass_trans,gauge_mul _ _ (whisker g (entry g n)),next_word]
    change traceTo g hg n _ * _=_
    rw [ih]; rfl

private theorem end_word (g n : ℕ) (h : n+1=count g) :
    gauge (whisker g (entry g n)) (pathClass (lastPath n h)) (whisker g (rim (-3))) =
      switch (visit g n) (visit_lt (by omega)) := by
  let k:=mate g (visit g n)
  have hK : k+1=2*g := last h
  have R : rim 5=rim (-3) := by
    apply Subtype.ext; rw [rim_south,rim_five]
  have wrap : gauge (whisker g (rim (right g k))) (pathClass (endPath k hK)) (whisker g (rim (-3)))=1 := by
    unfold endPath
    rw [pathClass_cast,gauge_cast (whisker g (rim (right g k))) (whisker g (rim 5)),edge_gauge,jump_refl]
    simpa only [bankJump,one_mul,mul_one] using same g R
  unfold lastPath
  rw [pathClass_cast,gauge_cast (whisker g (rim (right g k))) (whisker g (rim (-3))),wrap,jump_refl,mul_one,mul_one]
  rfl

/-- The actual based south boundary traversal, in traversal-order
multiplication, is the complete ordered product of the signed bank switches. -/
theorem actual_word (g : ℕ) (hg : 0<g) :
    toLoop (pathClass (loop g hg))=countWord g (count g) le_rfl := by
  let n:=count g-1
  have hn : n<count g := by dsimp [n]; have := count_pos hg; omega
  have eqn : n+1=count g := by dsimp [n]; omega
  have full : countWord g n hn.le * switch (visit g n) (visit_lt hn) = countWord g (count g) le_rfl := by
    have eqWord {a b : ℕ} (ha : a≤count g) (hb : b≤count g) (e : a=b) : countWord g a ha=countWord g b hb := by subst b; rfl
    exact eqWord (by omega : n+1≤count g) le_rfl eqn
  have e := gauge_mul (whisker g (rim (-3))) (pathClass (toVisit g hg n hn)) (whisker g (entry g n))
    (pathClass (lastPath n eqn)) (whisker g (rim (-3)))
  rw [←pathClass_trans] at e
  change gauge (whisker g (rim (-3))) (pathClass (loop g hg)) (whisker g (rim (-3))) =
    traceTo g hg n hn * _ at e
  rw [trace_word,end_word,full,root_whisker] at e
  have plain {X : Type} [TopologicalSpace X] {x : X} (c : Arrow x x) :
      PolygonTransport.gauge (.refl x) c (.refl x)=toLoop c := by simp [PolygonTransport.gauge]
  exact (plain (X:=Page g) (x:=root g) (pathClass (loop g hg))).symm.trans e

end EmbeddedSurfaces.Geometry.Seed.PageBoundaryWord
#print axioms EmbeddedSurfaces.Geometry.Seed.PageBoundaryWord.actual_word
#print axioms EmbeddedSurfaces.Geometry.Seed.PageBoundaryWord.switch_slot
