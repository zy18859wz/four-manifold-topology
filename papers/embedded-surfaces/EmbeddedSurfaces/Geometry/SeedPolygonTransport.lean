import EmbeddedSurfaces.Geometry.SeedPageCircuit
import EmbeddedSurfaces.Topology.BasedNaturality
import Mathlib.Analysis.Convex.Contractible
/-! Transport paths using the actual square before the paired ports are
identified. A change of polygon representative contributes a based loop. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.PolygonTransport
open ProductMarking HeightBall PageGaps PagePerimeter
variable {g : ℕ}

def quotient (g : ℕ) : C(Square,Page g) := ⟨Quotient.mk _,continuous_quotient_mk'⟩
abbrev root (g : ℕ) := quotient g (rim (-3))
abbrev GroupAt (g : ℕ) := Loops (Page g) (root g)
private instance : ContractibleSpace Square :=
  (convex_closedBall (0:Plane) (1:ℝ)).contractibleSpace ⟨(0:Plane),by simp⟩

def whisker (g : ℕ) (x : Square) : Arrow (root g) (quotient g x) :=
  (.mk (PathConnectedSpace.somePath (rim (-3)) x) : Arrow _ _).map (quotient g)

theorem traverse (g : ℕ) {x y : Square} (p : Arrow x y) :
    whisker g x ▷ p.map (quotient g) = whisker g y := by
  unfold whisker
  rw [←map_trans]
  exact congrArg (fun q : Arrow (rim (-3)) y => q.map (quotient g)) (Subsingleton.elim _ _)

theorem root_whisker (g : ℕ) : whisker g (rim (-3)) = .refl (root g) := by
  have e : (.mk (PathConnectedSpace.somePath (rim (-3)) (rim (-3))) : Arrow _ _) = .refl _ :=
    Subsingleton.elim _ _
  unfold whisker; rw [e]; rfl

section Gauge
variable {X : Type*} [TopologicalSpace X] {p x y z x' y' : X}
def gauge (a : Arrow p x) (c : Arrow x y) (b : Arrow p y) : Loops X p := toLoop (a ▷ c ▷ b.symm)
def jump (a : Arrow p x) (b : Arrow p y) (e : x=y) : Loops X p :=
  toLoop (a ▷ (b.cast rfl e).symm)

theorem jump_refl (a : Arrow p x) : jump a a rfl=1 := by
  unfold jump; simp

theorem jump_reverse (a : Arrow p x) (b : Arrow p y) (e : x=y) : jump b a e.symm=(jump a b e)⁻¹ := by
  subst y
  apply toPathClass_injective; simp [jump]

theorem gauge_mul (a : Arrow p x) (c : Arrow x y) (b : Arrow p y) (d : Arrow y z) (f : Arrow p z) :
    gauge a (c ▷ d) f = gauge a c b * gauge b d f := by
  apply toPathClass_injective; simp [gauge,Path.Homotopic.Quotient.trans_assoc]

theorem gauge_cast (a : Arrow p x) (b : Arrow p y) (A : Arrow p x') (B : Arrow p y')
    (c : Arrow x y) (hx : x'=x) (hy : y'=y) :
    gauge A (c.cast hx hy) B = jump A a hx * gauge a c b * jump b B hy.symm := by
  subst x'; subst y'
  apply toPathClass_injective; simp [gauge,jump,Path.Homotopic.Quotient.trans_assoc]
end Gauge

def valMap (g : ℕ) : C(Side g,Page g) := ⟨Subtype.val,continuous_subtype_val⟩
def pathClass {x y : Side g} (p : Path x y) : Arrow x.val y.val :=
  (Path.Homotopic.Quotient.mk p).map (valMap g)

theorem pathClass_trans {x y z : Side g} (a : Path x y) (b : Path y z) :
    pathClass (a.trans b)=pathClass a ▷ pathClass b := by
  unfold pathClass; rw [Path.Homotopic.Quotient.mk_trans,map_trans]

theorem pathClass_cast {x y x' y' : Side g} (p : Path x y) (hx : x'=x) (hy : y'=y) :
    pathClass (p.cast hx hy)=(pathClass p).cast (congrArg Subtype.val hx) (congrArg Subtype.val hy) := by
  subst x'; subst y'; rw [Path.Homotopic.Quotient.cast_rfl_rfl]; rfl

/-- Every free arc admits a lift into the square, hence has identity
transport when based by the canonical paths to its two ends. -/
theorem edge_gauge {a b : ℝ} (E : Edge g a b) :
    gauge (whisker g (rim a)) (pathClass E.path) (whisker g (rim b))=1 := by
  let q : Path (rim a) (rim b) :=
    { toFun := fun t => rim (Edge.slide a b t)
      continuous_toFun := rim.continuous.comp (by unfold Edge.slide; fun_prop)
      source' := congrArg rim (by simp [Edge.slide])
      target' := congrArg rim (by simp [Edge.slide]) }
  have e : pathClass E.path = (Path.Homotopic.Quotient.mk q).map (quotient g) := rfl
  rw [e]; unfold gauge
  rw [←Path.Homotopic.Quotient.trans_assoc,traverse]
  simp

def bankJump (g : ℕ) (x y : Square) (e : quotient g x=quotient g y) : GroupAt g :=
  jump (whisker g x) (whisker g y) e

theorem same (g : ℕ) {x y : Square} (h : x=y) : bankJump g x y (congrArg (quotient g) h)=1 := by
  subst y; exact jump_refl _

def identified (i : Fin g) (b : Bool) (u : unitInterval) :
    quotient g (port i b u)=quotient g (port i (!b) u) := Quotient.sound (Or.inr ⟨i,b,u,rfl,rfl⟩)

def generatorAt (i : Fin g) (b : Bool) (u : unitInterval) : GroupAt g :=
  bankJump g (port i b u) (port i (!b) u) (identified i b u)

private theorem route (f : C(unitInterval,Square)) (F : C(unitInterval,Page g))
    (e : (quotient g).comp f=F) {u v : unitInterval} (p : Arrow u v) :
    ((whisker g (f u)).cast rfl (congrArg (fun h : C(unitInterval,Page g) => h u) e.symm)) ▷ p.map F =
      (whisker g (f v)).cast rfl (congrArg (fun h : C(unitInterval,Page g) => h v) e.symm) := by
  subst F; simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
  rw [Path.Homotopic.Quotient.map_comp]; apply traverse

/-- The switch from one bank to the other gives the same based class at
every parameter of that port, including both endpoints. -/
theorem generator_constant (i : Fin g) (b : Bool) (u v : unitInterval) :
    generatorAt i b u = generatorAt i b v := by
  let F:=(quotient g).comp (port i b)
  have e : (quotient g).comp (port i (!b))=F := ContinuousMap.ext fun t => (identified i b t).symm
  let p : Arrow u v := .mk (PathConnectedSpace.somePath u v)
  have A:=route (port i b) F rfl p
  have B:=route (port i (!b)) F e p
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at A
  unfold generatorAt bankJump jump
  apply toPathClass_injective
  simp only [toPathClass_toLoop]
  rw [←A,←B]
  simp [Path.Homotopic.Quotient.trans_assoc]

def generator (i : Fin g) : GroupAt g := generatorAt i false 0

theorem generator_signed (i : Fin g) (b : Bool) (t : unitInterval) :
    generatorAt i b t = if b then (generator i)⁻¹ else generator i := by
  cases b
  · exact generator_constant i false t 0
  · change generatorAt i true t = (generatorAt i false 0)⁻¹
    rw [generator_constant i true t 0]
    exact jump_reverse _ _ (identified i false 0)

end EmbeddedSurfaces.Geometry.Seed.PolygonTransport
#print axioms EmbeddedSurfaces.Geometry.Seed.PolygonTransport.edge_gauge
#print axioms EmbeddedSurfaces.Geometry.Seed.PolygonTransport.generator_signed
