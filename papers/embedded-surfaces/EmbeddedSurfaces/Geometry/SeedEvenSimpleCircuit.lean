import EmbeddedSurfaces.Topology.FourEdgeCircle
import EmbeddedSurfaces.Geometry.SeedEvenFirstCircuit
import EmbeddedSurfaces.Geometry.SeedVerticalSourceCore

/-! The unbased four-piece itinerary is an embedded circle in the
polynomial surface. The page access that bases it is external to this
circle and is removed before testing injectivity. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace EmbeddedSurfaces.Geometry.Seed.EvenSimpleCircuit
open FirstChords EvenFirstCircuit PageBoundary ProductMarking
attribute [local irreducible] ProductMarking.actual Seed.level Seed.surface
variable {g : ℕ}
private def coords (x : surface g) : Page g × unitInterval := (surfaceEquiv g x).val
private theorem upper (y : Page g) : coords (Horizontal.upper g y)=(y,1) := (actual g).apply_symm_apply _
private theorem lower (y : Page g) : coords (Horizontal.lower g y)=(y,0) := (actual g).apply_symm_apply _
private theorem wall (x t : unitInterval) : coords ((height g).evalAt x t)=(southMap g x,unitInterval.symm t) := (actual g).apply_symm_apply _
private theorem south_inj : Injective (southMap g) := by
  intro a b h
  rcases Quotient.exact h with e|⟨i,v,u,e,_⟩
  · exact Subtype.ext (congrArg (fun q : HeightBall.Square => q.val.1) e)
  · exact ((by norm_num : (-1:ℝ)≠1) (congrArg (fun q : HeightBall.Square => q.val.2) e)).elim
private theorem fiber_inj (x : unitInterval) : Injective ((height g).evalAt x) := by
  intro a b h
  have e := congrArg coords h
  rw [wall,wall] at e
  exact unitInterval.symm_involutive.injective (congrArg Prod.snd e)

private theorem upper_fiber {q : Page g} {x t : unitInterval}
    (e : Horizontal.upper g q=(height g).evalAt x t) : q=southMap g x ∧ t=0 := by
  have h:=congrArg coords e
  rw [upper,wall] at h
  exact ⟨congrArg Prod.fst h,unitInterval.symm_eq_one.mp (congrArg Prod.snd h).symm⟩
private theorem lower_fiber {q : Page g} {x t : unitInterval}
    (e : Horizontal.lower g q=(height g).evalAt x t) : q=southMap g x ∧ t=1 := by
  have h:=congrArg coords e
  rw [lower,wall] at h
  exact ⟨congrArg Prod.fst h,unitInterval.symm_eq_zero.mp (congrArg Prod.snd h).symm⟩

def upperArm (a b : unitInterval) (i : Fin g) :=
  ((arc a b i false).map (Horizontal.upper g).continuous).trans ((height g).evalAt b)
def lowerArm (a b : unitInterval) (j : Fin g) :=
  ((height g).evalAt a).trans ((arc b a j true).symm.map (Horizontal.lower g).continuous)
def freeLoop (a b : unitInterval) (i j : Fin g) := (upperArm a b i).trans (lowerArm a b j).symm

theorem simple {a b : unitInterval} (hab : a<b) (i j : Fin g) :
    IsEmbedding (FourEdgeCircle.turn (freeLoop a b i j)) := by
  let A:=arc a b i false
  let B:=(arc b a j true).symm
  have ai : Injective A := (FirstChords.embedded hab i).1.injective
  have bi : Injective B := (FirstChords.embedded hab j).2.injective.comp unitInterval.symm_involutive.injective
  refine FourEdgeCircle.four (A.map (Horizontal.upper g).continuous) ((height g).evalAt b)
    ((height g).evalAt a) (B.map (Horizontal.lower g).continuous)
    ((Horizontal.pages_embedded g).1.injective.comp ai) (fiber_inj _) (fiber_inj _) ((Horizontal.pages_embedded g).2.injective.comp bi)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro t u e; obtain ⟨eqn,zero⟩:=upper_fiber e; exact ⟨ai (eqn.trans A.target.symm),zero⟩
  · intro t u e; obtain ⟨eqn,one⟩:=lower_fiber e.symm; exact ⟨one,bi (eqn.trans B.source.symm)⟩
  · intro t u e; obtain ⟨eqn,zero⟩:=upper_fiber e; exact ⟨ai (eqn.trans A.source.symm),zero⟩
  · intro t u e; obtain ⟨eqn,one⟩:=lower_fiber e.symm; exact ⟨one,bi (eqn.trans B.target.symm)⟩
  · intro t u e
    have h := congrArg coords e
    change coords (Horizontal.upper g (A t))=coords (Horizontal.lower g (B u)) at h
    rw [upper,lower] at h
    exact one_ne_zero (congrArg Prod.snd h)
  · intro t u e
    have h := congrArg coords e
    rw [wall,wall] at h
    exact hab.ne' (south_inj (congrArg Prod.fst h))

/-- Removing the once-traversed approach and its return gives exactly the
simple free loop, with its actual continuous traversal parameter. -/
theorem based_free (a b : unitInterval) (i j : Fin g) :
    let p:=(approach g a).map (Horizontal.upper g).continuous
    Path.Homotopic.Quotient.mk (circuit a b i j)= .mk p ▷ .mk (freeLoop a b i j) ▷ (Path.Homotopic.Quotient.mk p).symm := by
  simp only [circuit,freeLoop,upperArm,lowerArm,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,rev_trans,
    Path.Homotopic.Quotient.trans_assoc,←Path.map_symm,rev_rev]

def curve (a b : unitInterval) (i j : Fin g) : C(Circle,surface g) :=
  (FourEdgeCircle.turn (freeLoop a b i j)).comp (RimIncidence.angleEquiv.symm : C(Circle, AddCircle (1:ℝ)))

theorem curve_parameter (a b : unitInterval) (i j : Fin g) (t : unitInterval) :
    curve a b i j (Rim.Cutoff.turn t)=freeLoop a b i j t := by
  have val : RimIncidence.angleEquiv.symm (Rim.Cutoff.turn t)=(t.val : AddCircle (1:ℝ)) := by
    apply RimIncidence.angleEquiv.injective
    rw [Homeomorph.apply_symm_apply]
    simp [RimIncidence.angleEquiv,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Rim.Cutoff.turn]
  exact (congrArg (FourEdgeCircle.turn (freeLoop a b i j)) val).trans (FourEdgeCircle.turn_at _ t)

private theorem bclass {X : Type} [TopologicalSpace X] {z x y : X} (p : Path z x) (q : Path y y) (f : Path x x)
    (h : ∀ t,q t=f t) :
    ∃ b : Path z y, toLoop (.mk b ▷ .mk q ▷ (Path.Homotopic.Quotient.mk b).symm)=
      toLoop (.mk p ▷ .mk f ▷ (Path.Homotopic.Quotient.mk p).symm) := by
  have e := h 0
  rw [Path.source,Path.source] at e
  subst y
  have eqn : q=f := Path.ext (funext h)
  exact ⟨p,congrArg (fun l : Path x x => toLoop (.mk p ▷ .mk l ▷ (Path.Homotopic.Quotient.mk p).symm)) eqn⟩

/-- An actual embedded standard circle in the even seed surface represents
the first signed word with the common south basing. -/
theorem first (r : ℕ) (hr : 0<r) :
    ∃ γ : C(Circle,surface (2*r)), IsEmbedding γ ∧
      ∃ p : Path (Horizontal.upper (2*r) (south (2*r))) (γ 1),
        toLoop (.mk p ▷ .mk (Rim.Cutoff.turn.map γ.continuous) ▷ (Path.Homotopic.Quotient.mk p).symm)=
          EvenFirstWord.candidate r hr := by
  let a : unitInterval := ⟨1/4,by constructor <;> norm_num⟩
  let b := half
  let i : Fin (2*r):=⟨0,by omega⟩
  let j : Fin (2*r):=⟨1,by omega⟩
  have hab : a<b := by change (1/4:ℝ)<1/2; norm_num
  let γ := curve a b i j
  let p := (approach (2*r) a).map (Horizontal.upper _).continuous
  obtain ⟨q,eqn⟩:=bclass p (Rim.Cutoff.turn.map γ.continuous) (freeLoop a b i j) (curve_parameter a b i j)
  exact ⟨γ,(simple hab i j).comp RimIncidence.angleEquiv.symm.isEmbedding,q,
    eqn.trans ((congrArg toLoop (based_free a b i j).symm).trans (circuit_word a b i j))⟩

end EmbeddedSurfaces.Geometry.Seed.EvenSimpleCircuit
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenSimpleCircuit.simple
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenSimpleCircuit.based_free
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenSimpleCircuit.first
