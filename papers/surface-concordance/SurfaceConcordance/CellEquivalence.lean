import SurfaceConcordance.CellMarked
import SurfaceConcordance.CellRelabel
import SurfaceConcordance.AmbientLaws

/-! Change of space and base path on the cubical groups. The path
starts at the ambient basepoint, as in the manuscript. -/
noncomputable section
namespace SurfaceConcordance
open Topology CategoryTheory SmoothInterior
open scoped Manifold ContDiff
variable {X W S : Type*} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace S]

def IsEquivalence (i : C(X,W)) : Prop :=
  ∃ r : C(W,X), (r.comp i).Homotopic (.id X) ∧ (i.comp r).Homotopic (.id W)

theorem IsEquivalence.connected {i : C(X,W)} (h : IsEquivalence i)
    [PathConnectedSpace W] : PathConnectedSpace X := by
  obtain ⟨r,⟨H⟩,_⟩ := h
  refine ⟨⟨r (Classical.arbitrary W)⟩,fun x y => ?_⟩
  exact (show Joined (r (i x)) x from ⟨H.evalAt x⟩).symm.trans
    (((PathConnectedSpace.joined (i x) (i y)).map r.continuous).trans ⟨H.evalAt y⟩)

variable (i : C(X,W)) (he : IsEquivalence i) (x : X) {w : W} (b : Path w (i x))

/-- Homotopy invariance of the fundamental group with change of base point. -/
axiom External.pi_one_equiv (i : C(X,W)) (he : IsEquivalence i) (x : X) {w : W}
    (b : Path w (i x)) : Function.Bijective (surfaceHom i x b)

/-- Naturality of the fundamental group action for a homotopy equivalence. -/
axiom External.pi_two_equiv (i : C(X,W)) (he : IsEquivalence i) (x : X) {w : W}
    (b : Path w (i x)) : ∃ L : PiTwo X x ≃ₗ[ℤ] PiTwo W w,
      ∀ a z, L (piTwoRep X x a z) = piTwoRep W w (surfaceHom i x b a) (L z)

def postCube (a : GenLoop (Fin 3) X x) : GenLoop (Fin 3) W (i x) :=
  ⟨i.comp a.val,fun z h => congrArg i (a.property z h)⟩

/-- Homotopy invariance on cubical π₃ with the map specified on representatives. -/
axiom External.pi_three_equiv (i : C(X,W)) (he : IsEquivalence i) (x : X) {w : W}
    (b : Path w (i x)) : ∃ L : PiThree X x ≃+ PiThree W w,
      ∀ a : GenLoop (Fin 3) X x, ∀ c : GenLoop (Fin 3) W w,
        L (Additive.ofMul ⟦a⟧) = Additive.ofMul ⟦c⟧ ↔ movingBoundary b c (postCube i x a)

def groupChange := MulEquiv.ofBijective (surfaceHom i x b) (External.pi_one_equiv i he x b)
def threeChange := (External.pi_three_equiv i he x b).choose

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem change_comp (f : C(S,X)) (v : S) (b : Path w (i (f v))) (a : FundamentalGroup S v) :
    surfaceHom i (f v) b (FundamentalGroup.map f v a) = surfaceHom (i.comp f) v b a := by
  obtain ⟨γ,eq⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  have k : FundamentalGroup.fromPath ⟦γ⟧ = a := End.ext eq
  subst a
  rfl

include he in
theorem cohomology_interior (f : C(S,X)) (v : S) (b : Path w (i (f v)))
    (h : H1Vanishing ((piTwoRep W w).comp (surfaceHom (i.comp f) v b))) :
    H1Vanishing (Cell.coeff f v) := by
  obtain ⟨L,comm⟩ := External.pi_two_equiv i he (f v) b
  have law (a : FundamentalGroup S v) (m : PiTwo X (f v)) :
      L (Cell.coeff f v a m) = ((piTwoRep W w).comp (surfaceHom (i.comp f) v b)) a (L m) := by
    exact (comm _ m).trans (by rw [change_comp]; rfl)
  intro c hc
  obtain ⟨m,hm⟩ := h (L ∘ c) (by
    intro g k
    simp only [Function.comp_apply,hc,map_add,law])
  obtain ⟨z,rfl⟩ := L.surjective m
  exact ⟨z,fun g => L.injective (by rw [map_sub,law]; exact hm g)⟩

end SurfaceConcordance
