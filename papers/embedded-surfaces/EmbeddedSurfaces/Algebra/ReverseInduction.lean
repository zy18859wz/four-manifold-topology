import EmbeddedSurfaces.Algebra.RimRetraction
import EmbeddedSurfaces.Algebra.CurveRecovery

/-! # Reverse induction along a finite surgery tower

The algebraic part of §14 of Niu v2. A tower stores the preceding results
required at each individual surgery, including the recognition and
conjugacy theorems. The initial push-off is assumed injective; all later
injections follow from the stage retractions. No geometric existence
statement or triviality of an actual mapping class is asserted here.
-/

namespace EmbeddedSurfaces.ReverseInduction
open CurveRecovery
open scoped commutatorElement

universe u v
variable {P : Type v} [Group P]

/-- The exterior group, its marked meridian, and its push-off from one
fixed, based source group. -/
structure Stage (P : Type v) [Group P] where
  carrier : Type u
  [group : Group carrier]
  meridian : carrier
  pushOff : P →* carrier

attribute [instance] Stage.group

/-- A single recorded step. The recognition field is precisely the
conjugacy-class recognition property of §10; it does not grant recovery
of the curve or descent of the automorphism. -/
structure Step (old new : Stage.{u} P) (d : P) where
  r : new.carrier →* old.carrier
  onto : Function.Surjective r
  meridian : r new.meridian = old.meridian
  pushOff : ∀ x, r (new.pushOff x) = old.pushOff x
  vertex : Subgroup new.carrier
  core : new.carrier
  basing : new.carrier
  creation : Subgroup.zpowers (new.pushOff d) = Subgroup.zpowers (MulAut.conj basing core)
  center : vertexCenter vertex = Subgroup.zpowers core
  slope : r core = old.pushOff d
  kernel : r.ker = Subgroup.normalClosure ((⁅vertex,vertex⁆ : Subgroup _) : Set _)
  recognizes : ∀ a : new.carrier ≃* new.carrier, a new.meridian = new.meridian →
    ∃ g, vertex.map a.toMonoidHom = vertex.map (MulAut.conj g).toMonoidHom
  oldConjugacy : reflectsCyclicConjugates old.pushOff d
  infiniteOrder : ¬IsOfFinOrder d

/-- Finite towers record labels in the chronological order of the surgeries. -/
inductive Tower (initial : Stage.{u} P) : Stage.{u} P → List P → Type (max (u+1) v) where
  | start : Tower initial initial []
  | add {old new : Stage P} {labels : List P} {d : P} (previous : Tower initial old labels)
      (step : Step old new d) : Tower initial new (labels ++ [d])

namespace Tower

variable {initial last : Stage.{u} P} {labels : List P}

theorem pushOff_injective (T : Tower initial last labels)
    (hi : Function.Injective initial.pushOff) : Function.Injective last.pushOff := by
  induction T with
  | start => exact hi
  | add previous step ih =>
    intro x y hxy
    apply ih
    simpa only [step.pushOff] using congrArg step.r hxy

/-- Starting with a single marked automorphism of the final exterior,
the very same automorphism of the based surface group preserves the
conjugacy class of each earlier curve up to inversion. -/
theorem recover_all (T : Tower initial last labels) (hi : Function.Injective initial.pushOff)
    (f : P ≃* P) (a : last.carrier ≃* last.carrier) (hμ : a last.meridian = last.meridian)
    (he : ∀ x, a (last.pushOff x) = last.pushOff (f x)) :
    ∀ d ∈ labels, ∃ u : P, f d = MulAut.conj u d ∨ f d = MulAut.conj u d⁻¹ := by
  induction T with
  | start => simp
  | @add old new labels d prev step ih =>
    obtain ⟨g, hg⟩ := step.recognizes a hμ
    have hinfinite : ¬IsOfFinOrder (f d) := by
      rintro h
      obtain ⟨n, hn, hpow⟩ := h.exists_pow_eq_one
      exact step.infiniteOrder <| isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn,
        f.injective (by rw [map_pow, hpow, map_one])⟩
    have latest := recover_after_recognition old.pushOff new.pushOff step.r
      (prev.pushOff_injective hi) step.pushOff f a he d hinfinite step.vertex
      step.core step.basing g step.creation step.center hg step.slope step.oldConjugacy
    have invariant : step.r.ker.map a.toMonoidHom = step.r.ker := by
      rw [step.kernel]
      exact RimSurgery.derivedClosure_invariant _ _ g hg
    let b := Descent.descend step.r step.onto a invariant
    have bμ : b old.meridian = old.meridian := by
      rw [← step.meridian]
      exact Descent.descend_fixes _ _ _ invariant _ hμ
    have be (x : P) : b (old.pushOff x) = old.pushOff (f x) := by
      rw [← step.pushOff, ← step.pushOff]
      exact Descent.descend_intertwines _ _ _ invariant f new.pushOff he x
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ih b bμ be c hc
    · obtain rfl := List.mem_singleton.mp hc
      exact latest

end Tower
end EmbeddedSurfaces.ReverseInduction
