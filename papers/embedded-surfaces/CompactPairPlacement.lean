import ArcMarkedCompactComparison

/-! Change of coordinates of a surface cut along an annulus. Only the
image of the connecting arc (as a subset), its endpoints and the oriented
boundary circles are marked. Speed on any of the three paths is free. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open Seed ProductMarking PageBoundary
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Traversal with a change of time fixing the initial and final point. -/
def SameTraversal {a b x y : Y} (p : Path a b) (q : Path x y) : Prop :=
  ∃ f : C(I,I), f 0=0 ∧ f 1=1 ∧ ∀ t,p t=q (f t)

private theorem traversal_eq {a b x y : Y} (p : Path a b) (q : Path x y)
    (i : x=a) (j : y=b) (h : SameTraversal p q) :
    eqArrow i ▷ .mk p ▷ (eqArrow j).symm=.mk q := by
  obtain ⟨f,h₀,h₁,time⟩:=h
  let q':=q.reparam f f.continuous h₀ h₁
  have v:=pathValues p q' i j time
  exact v.trans (Path.Homotopic.Quotient.eq.mpr ⟨(Path.Homotopy.reparam q f f.continuous h₀ h₁).symm⟩)

private theorem arc_traversal {a b x y : Y} (p : Path a b) (q : Path x y)
    (emb : IsEmbedding q) (h₀ : a=x) (h₁ : b=y) (im : range p ⊆ range q) : SameTraversal p q := by
  let l : C(I,range q):=⟨fun t=>⟨p t,im ⟨t,rfl⟩⟩,p.continuous.subtype_mk _⟩
  let f:= (emb.toHomeomorph.symm : C(range q,I)).comp l
  have back (t) : p t=q (f t) := (congrArg Subtype.val (emb.toHomeomorph.apply_symm_apply (l t))).symm
  exact ⟨f,emb.injective ((back 0).symm.trans ((p.source.trans h₀).trans q.source.symm)),
    emb.injective ((back 1).symm.trans ((p.target.trans h₁).trans q.target.symm)),back⟩

variable {S : ClosedOriented 2} (A : Site S) (a : Path (bank A false) (bank A true)) (r : ℕ)
/-- A compact-surface homeomorphism preserving the endpoints, the arc
image, and the two oriented banks. The signs are those of the displayed
angular turns. The condition on the arc is purely set-theoretic. -/
structure CompactPairPlacement where
  map : compactCut A ≃ₜ Page (2*r+1)
  negative : SameTraversal ((compactLap A false).map map.continuous) (OddBoundaryWord.lap r)
  positive : SameTraversal ((compactLap A true).map map.continuous) (mainLap r)
  access : MapsTo map (range a) (range (OddAccess.beta r))

private theorem first_point {a b c d : Y} {p : Path a b} {q : Path c d} (h : SameTraversal p q) : a=c := by
  obtain ⟨f,zero,_,time⟩:=h
  exact p.source.symm.trans ((time 0).trans ((congrArg q zero).trans q.source))

variable {A a r} (M : CompactPairPlacement A a r)

def CompactPairPlacement.comparison : CompactComparison A a r := by
  have e₀:=first_point M.negative
  have e₁:=first_point M.positive
  let q:=(OddAccess.beta r).symm
  have inj : Injective q := (OddAccess.injective r).comp unitInterval.symm_bijective.injective
  letI : T2Space (Page (2*r+1)):=M.map.symm.isEmbedding.t2Space
  have emb:=q.continuous.isClosedEmbedding inj
  have im : range (a.map M.map.continuous)⊆range q := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨w,eqn⟩:=M.access (show a t∈range a from ⟨t,rfl⟩)
    exact ⟨unitInterval.symm w,by simpa [q,Path.symm_apply] using eqn⟩
  have time:=arc_traversal (a.map M.map.continuous) q emb.isEmbedding e₀ e₁ im
  let x:=eqArrow e₀.symm
  let y:=eqArrow e₁.symm
  refine ⟨M.map.toHomotopyEquiv,x,y,?_,traversal_eq _ _ e₀.symm e₀.symm M.negative,
    traversal_eq _ _ e₁.symm e₁.symm M.positive⟩
  let l : Arrow _ _ := (.mk a : Arrow _ _).map M.map.toHomotopyEquiv.toFun
  let b : Arrow _ _ := .mk (OddAccess.beta r)
  have v : x ▷ l ▷ y.symm=b.symm:=traversal_eq _ _ e₀.symm e₁.symm time
  change (b ▷ x) ▷ l=y
  calc
    _=(b ▷ (x ▷ l ▷ y.symm)) ▷ y := by simp [Path.Homotopic.Quotient.trans_assoc]
    _=y := by rw [v]; simp

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.CompactPairPlacement.comparison
