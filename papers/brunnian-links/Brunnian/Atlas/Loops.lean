module

public import Brunnian.Geometry.Fundamental

/-!
# Changing models in the fundamental groupoid

Transport of a group homomorphism along a commutative square of spaces,
with arbitrary choices of source point and of the target whisker.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Function CategoryTheory

section Algebra

variable {A B C D E F : Type} [Group A] [Group B] [Group C] [Group D] [Group E] [Group F]

/-- Isomorphism in the category of arrows of groups. -/
def Matched (p : A →* B) (q : C →* D) : Prop :=
  ∃ (u : A ≃* C) (v : B ≃* D), ∀ x, v (p x) = q (u x)

namespace Matched

variable {p : A →* B} {q : C →* D} {r : E →* F}

@[refl] theorem refl (p : A →* B) : Matched p p :=
  ⟨MulEquiv.refl _,MulEquiv.refl _,fun _ => rfl⟩

@[symm] theorem symm (h : Matched p q) : Matched q p := by
  obtain ⟨u,v,h⟩ := h
  refine ⟨u.symm,v.symm,fun x => ?_⟩
  rw [v.symm_apply_eq,h,u.apply_symm_apply]

@[trans] theorem trans (h : Matched p q) (k : Matched q r) : Matched p r := by
  obtain ⟨u,v,h⟩ := h
  obtain ⟨w,t,k⟩ := k
  exact ⟨u.trans w,v.trans t,fun x => (congrArg t (h x)).trans (k _)⟩

theorem properties (h : Matched p q) :
    (Injective p ↔ Injective q) ∧ (Bijective p ↔ Bijective q) ∧
    ((∃ x, p x ≠ 1) ↔ ∃ x, q x ≠ 1) := by
  have imp {G H K L : Type} [Group G] [Group H] [Group K] [Group L]
      {a : G →* H} {b : K →* L} (z : Matched a b) :
      (Injective b → Injective a) ∧ (Surjective b → Surjective a) ∧
      ((∃ x, a x ≠ 1) → ∃ x, b x ≠ 1) := by
    obtain ⟨u,v,e⟩ := z
    refine ⟨fun hb x y hx => u.injective (hb ?_),?_,?_⟩
    · rw [← e,← e,hx]
    · intro hb y
      obtain ⟨x,hx⟩ := hb (v y)
      exact ⟨u.symm x,v.injective (by rw [e,u.apply_symm_apply,hx])⟩
    · rintro ⟨x,hx⟩
      exact ⟨u x,fun k => hx (v.injective (by rw [e,k,map_one]))⟩
  obtain ⟨i,s,z⟩ := imp h
  obtain ⟨j,t,w⟩ := imp h.symm
  exact ⟨⟨j,i⟩,⟨fun hp => ⟨j hp.1,t hp.2⟩,fun hq => ⟨i hq.1,s hq.2⟩⟩,z,w⟩

end Matched
end Algebra

namespace Matched
open FundamentalGroup

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W]

theorem base [PathConnectedSpace X] (f : C(X,Y)) (x y : X) :
    Matched (map f x) (map f y) := by
  let e : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y :=
    (Groupoid.isoEquivHom _ _).symm ⟦PathConnectedSpace.somePath x y⟧
  let F := FundamentalGroupoid.map f
  exact ⟨e.conj,(F.mapIso e).conj,fun a => congrArg End.of (F.map_conj e a).symm⟩

def via (j : X ≃ₜ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (j x) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv j.toHomotopyEquiv
    ).fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x)

theorem action_comp (f : C(X,Y)) (g : C(Y,Z)) (x : X) (a : FundamentalGroup X x) :
    map g (f x) (map f x a) = map (g.comp f) x a := by
  apply End.ext
  obtain ⟨a⟩ := a
  induction a using Quotient.inductionOn
  rfl

theorem square [PathConnectedSpace Z] (u : X ≃ₜ Z) (v : Y ≃ₜ W) (f : C(X,Y)) (g : C(Z,W))
    (h : ∀ x, v (f x) = g (u x)) (x : X) (z : Z) :
    Matched (map f x) (map g z) := by
  let a : C(X,Z) := ⟨u,u.continuous⟩
  let b : C(Y,W) := ⟨v,v.continuous⟩
  have eq : b.comp f = g.comp a := ContinuousMap.ext h
  have s : Matched (map f x) (map (b.comp f) x) :=
    ⟨MulEquiv.refl _,via v (f x),action_comp f b x⟩
  have t : Matched (map (g.comp a) x) (map g (u x)) :=
    ⟨via u x,MulEquiv.refl _,fun l => (action_comp a g x l).symm⟩
  rw [eq] at s
  exact (s.trans t).trans (base g (u x) z)

theorem induced {n m : ℕ} {M : Body n} {N : Body m} {f : V → V} {p : M.π →* N.π}
    (g : C(M.pts,N.pts)) (hg : ∀ x, (g x).val = f x) (hp : Induces M N f p) :
    Matched (map g M.base) p := by
  obtain ⟨G,hG,e,k⟩ := hp
  have eq : G = g := ContinuousMap.ext fun x => Subtype.ext ((hG x).trans (hg x).symm)
  subst G
  exact ⟨MulEquiv.refl _,e.conj,k⟩

end Matched
end Brunnian.Classifying
