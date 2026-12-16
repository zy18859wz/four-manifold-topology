module

public import Brunnian.StandardDisk.Hemispheres

/-!
# The topological double

The quotient identifies opposite copies of each boundary point. A
smooth pair of hemisphere charts identifies the resulting space with
the round sphere and specifies both inclusion maps.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function Topology
open Appendix (S)

abbrev Copies := B 4 ⊕ B 4

def forget : Copies → B 4 := Sum.elim id id

def gluing : Setoid Copies where
  r x y := x = y ∨ forget x = forget y ∧ forget x ∈ face 4
  iseqv := by
    refine ⟨fun _ => Or.inl rfl,?_,?_⟩
    · rintro _ _ (rfl | ⟨e,h⟩)
      · exact Or.inl rfl
      exact Or.inr ⟨e.symm,e ▸ h⟩
    · intro x y z h k
      rcases h with rfl|⟨e,p⟩
      · exact k
      rcases k with rfl|⟨d,_⟩
      · exact Or.inr ⟨e,p⟩
      exact Or.inr ⟨e.trans d,p⟩

abbrev Double := Quotient gluing

def upperCopy (x : B 4) : Double := Quotient.mk gluing (Sum.inl x)
def lowerCopy (x : B 4) : Double := Quotient.mk gluing (Sum.inr x)

theorem glued_iff (x y : B 4) : upperCopy x = lowerCopy y ↔ x = y ∧ x ∈ face 4 := by
  rw [upperCopy,lowerCopy,Quotient.eq]
  change Sum.inl x = (Sum.inr y : Copies) ∨ x = y ∧ x ∈ face 4 ↔ _
  simp

namespace DoubleChart
variable (c : DoubleChart)

def halves : Copies → S 4 := Sum.elim c.northMap c.southMap

theorem halves_iff (x y : Copies) : c.halves x = c.halves y ↔ gluing.r x y := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      change c.northMap x = c.northMap y ↔
        (Sum.inl x : Copies) = Sum.inl y ∨ x = y ∧ x ∈ face 4
      simp [c.north_inj.eq_iff]
      exact fun e _ => e
    | inr y =>
      change c.northMap x = c.southMap y ↔
        (Sum.inl x : Copies) = Sum.inr y ∨ x = y ∧ x ∈ face 4
      simp [c.meet]
  | inr x =>
    cases y with
    | inr y =>
      change c.southMap x = c.southMap y ↔
        (Sum.inr x : Copies) = Sum.inr y ∨ x = y ∧ x ∈ face 4
      simp [c.south_inj.eq_iff]
      exact fun e _ => e
    | inl y =>
      change c.southMap x = c.northMap y ↔
        (Sum.inr x : Copies) = Sum.inl y ∨ x = y ∧ x ∈ face 4
      rw [eq_comm,c.meet]
      simp only [reduceCtorEq,false_or]
      constructor
      · rintro ⟨rfl,h⟩
        exact ⟨rfl,h⟩
      · rintro ⟨rfl,h⟩
        exact ⟨rfl,h⟩

def glued : Double → S 4 :=
  Quotient.lift c.halves fun x y h => (c.halves_iff x y).mpr h

theorem glued_continuous : Continuous c.glued :=
  continuous_quot_lift (r := gluing.r) (fun x y h => (c.halves_iff x y).mpr h)
    (c.north_continuous.sumElim c.south_continuous)

theorem glued_bijective : Bijective c.glued := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro u v e
    exact Quotient.sound ((c.halves_iff u v).mp e)
  · intro z
    rcases c.cover.ge (mem_univ z) with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨upperCopy x,rfl⟩
    · exact ⟨lowerCopy y,rfl⟩

def homeo : Double ≃ₜ S 4 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective c.glued c.glued_bijective)
    c.glued_continuous

@[simp] theorem homeo_upper (x : B 4) : c.homeo (upperCopy x) = c.northMap x := rfl
@[simp] theorem homeo_lower (x : B 4) : c.homeo (lowerCopy x) = c.southMap x := rfl

end DoubleChart
end Brunnian.StandardDisk
