import SurfaceConcordance.OrientedMonodromy

/-! Changing the chosen vertex frames changes the singular orientation
cocycle by the coboundary of the pointwise change of frames. -/
noncomputable section
namespace SurfaceConcordance.SignLine
open FamilyParity
open scoped Classical

def changeBit {E : Type*} (p q : E) : ZMod 2 := if p = q then 0 else 1

theorem changeBit_add {E : Type*} (e : E ≃ Fin 2) (p q r : E) :
    changeBit p q + changeBit q r = changeBit p r := by
  by_cases h : p = q
  · subst q; simp [changeBit]
  by_cases k : q = r
  · subst r; simp [changeBit]
  have h₁ := e.injective.ne h
  have h₂ := e.injective.ne k
  have eq : p = r := e.injective (by omega)
  rw [changeBit,changeBit,changeBit,ite_eq_right h,ite_eq_right k,ite_eq_left eq]
  decide

theorem changeBit_injective {E F : Type*} {f : E → F} (inj : Function.Injective f) (p q : E) :
    changeBit (f p) (f q) = changeBit p q := by simp [changeBit,inj.eq_iff]

theorem edge_changeBit {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    (hp : IsCoveringMap p) (s : ∀ x, (p ⁻¹' {x}) ≃ Fin 2) {x y : B} (a : Path x y) :
    transportBit hp s a =
      changeBit (hp.monodromy (Path.Homotopic.Quotient.mk a) ((s x).symm 0)) ((s y).symm 0) := by
  unfold transportBit changeBit
  by_cases h : hp.monodromy (Path.Homotopic.Quotient.mk a) ((s x).symm 0) = (s y).symm 0
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]

variable {M Y : Type*} [TopologicalSpace M] [T2Space M] {A : M → Y}
    (s : ∀ x : UnorderedDouble A, (frameProjection ⁻¹' {x}) ≃ Fin 2)

def frameChange (x : UnorderedDouble A) : ZMod 2 :=
  changeBit ((s x).symm 0) ((frameNumbering x).symm 0)

theorem edge_coboundary {x y : UnorderedDouble A} (a : Path x y) :
    transportBit frameCover s a = frameChange s x + w1Cochain a + frameChange s y := by
  let w := frameCover.monodromy (Path.Homotopic.Quotient.mk a)
  have inj := (frameCover.monodromy_bijective (Path.Homotopic.Quotient.mk a)).injective
  let x₁ := (s x).symm 0
  let x₀ := (frameNumbering x).symm 0
  let y₁ := (s y).symm 0
  let y₀ := (frameNumbering y).symm 0
  have order : changeBit y₁ y₀ = changeBit y₀ y₁ := by simp [changeBit,eq_comm]
  have calcBits : changeBit (w x₁) y₁ =
      changeBit x₁ x₀ + changeBit (w x₀) y₀ + changeBit y₁ y₀ := by
    rw [order, ← changeBit_injective inj x₁ x₀,changeBit_add (s y),changeBit_add (s y)]
  rw [w1Cochain,edge_changeBit,edge_changeBit]
  exact calcBits

theorem loop_invariant {x : UnorderedDouble A} (a : Path x x) :
    transportBit frameCover s a = w1Cochain a := by
  rw [edge_coboundary,add_comm (frameChange s x),add_assoc,ZModModule.add_self,add_zero]

end SurfaceConcordance.SignLine
