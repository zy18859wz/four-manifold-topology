module

public import Brunnian.Geometry.Excision
import Mathlib.GroupTheory.PushoutI

/-!
# Injectivity on a collared amalgam

The Seifert–van Kampen input is the same group pushout universal property
used for excision. The group-theoretic normal form theorem is Mathlib's
`Monoid.PushoutI.of_injective`. We transfer it to any chosen pushout, then
account for the change of basing on the outside map.
-/

noncomputable section

namespace Brunnian

open Function Set

section

variable {D A B X : Type} [Group D] [Group A] [Group B] [Group X]

private def Side (A B : Type) : Bool → Type
  | false => A
  | true => B

private instance (k : Bool) : Group (Side A B k) :=
  match k with
  | false => inferInstanceAs (Group A)
  | true => inferInstanceAs (Group B)

private def edges (i : D →* A) (j : D →* B) : (k : Bool) → D →* Side A B k
  | false => i
  | true => j

/-- For an amalgamation along monomorphisms, the first factor includes
injectively in any group pushout. -/
public theorem PiPushout.left_injective {i : D →* A} {j : D →* B} {a : A →* X} {b : B →* X}
    (P : PiPushout i j a b) (hi : Injective i) (hj : Injective j) : Injective a := by
  let φ := edges i j
  let u : A →* Monoid.PushoutI φ := Monoid.PushoutI.of (φ := φ) false
  let v : B →* Monoid.PushoutI φ := Monoid.PushoutI.of (φ := φ) true
  have he (z : D) : u (i z) = v (j z) :=
    (Monoid.PushoutI.of_apply_eq_base φ false z).trans
      (Monoid.PushoutI.of_apply_eq_base φ true z).symm
  obtain ⟨t, ht, _⟩ := P.lift u v he
  have hφ : ∀ k, Injective (φ k) := by
    rintro (_ | _)
    · exact hi
    · exact hj
  have hu : Injective u := Monoid.PushoutI.of_injective hφ false
  intro x y h
  exact hu ((ht x).symm.trans ((congrArg t h).trans (ht y)))

end

/-- Injectivity of the induced map does not depend on the basing. -/
public theorem Induces.injective_rebase {r s : ℕ} {A : Body r} {B : Body s} {f : V → V}
    {φ ψ : A.π →* B.π} (h : Induces A B f φ) (k : Induces A B f ψ)
    (hi : Injective φ) : Injective ψ := by
  obtain ⟨u, hu⟩ := h.conjugate k
  intro x y hxy
  rw [hu, hu] at hxy
  exact hi (mul_left_cancel (mul_right_cancel hxy))

/-- A compact piece with connected boundary in the interior of a four-manifold
is π₁-injective if both seam maps are π₁-injective. -/
public theorem ExcisionInputs.injective (vk : ExcisionInputs)
    {A X B : Four} {D : Body 3} (a : Emb A X)
    (ha : a.f '' A.pts ⊆ int4 X.pts) (hc : A.Compact) (hD : D.pts = bd4 A.pts)
    (hB : B.pts = X.pts \ a.f '' int4 A.pts) (i : Emb D A) (j : Emb D B)
    (hi : i.f = id) (hj : j.f = a.f) (bi : Injective i.π) (bj : Injective j.π) :
    Injective a.π := by
  obtain ⟨l, _, hl, _, p⟩ := vk.vanKampen a hc (mapsTo_iff_image_subset.mpr ha) hB i hD hi
  have he : EqOn j.f l.f D.pts := fun _ _ => congrFun (hj.trans hl.symm) _
  exact p.left_injective bi ((j.induced.congr he).injective_rebase l.induced bj)

end Brunnian
