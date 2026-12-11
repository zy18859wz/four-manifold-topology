import SurfaceConcordance.BoundaryParity
import SurfaceConcordance.Tracks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A mod-two boundary calculation with no assumptions on the two-cover
beyond the covering property and the cardinality of each fiber. -/
noncomputable section
namespace SurfaceConcordance.FamilyParity
open scoped Classical
universe u v

abbrev Round := AddCircle (1 : ℝ)

/-- A genuine topological manifold boundary, through half-plane charts.
Compactness and Hausdorff separation are imposed where needed. -/
def SurfaceBoundary (B : Type*) [TopologicalSpace B] (bdry : Set B) : Prop :=
  ∀ x : B, ∃ e : OpenPartialHomeomorph B (ℝ × Set.Ici (0:ℝ)),
    x ∈ e.source ∧ ∀ y ∈ e.source, y ∈ bdry ↔ (e y).2.val = 0

def leg₀ : Path ((0,0) : I × I) (1,0) := Path.id.prod (Path.refl 0)
def leg₁ : Path ((1,0) : I × I) (1,1) := (Path.refl _).prod Path.id
def hypotenuse : Path ((0,0) : I × I) (1,1) := Path.id.prod Path.id

/-- Traverse the whole circle once. -/
def circuit : Path ((0:ℝ) : Round) ((0:ℝ) : Round) := AddCircle.zsmulLoop (1 : ℝ) 0 1

/-- The ordinary mod-2 fundamental class boundary theorem, in dimension two,
in singular-chain notation. A triangle is the region 0 ≤ t ≤ s ≤ 1 inside
the square. It is a retract of the square by (s,t) ↦ (max s t,t), so maps
on the square suffice. Equality of formal sums is tested against all
functions on singular 1-simplices, with no cocycle restriction.

See docs/FamilyParity.md for the source and the change of notation. -/
def SurfaceFundamentalClass : Prop :=
  ∀ (B : Type u) [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (bdry : Set B), SurfaceBoundary B bdry →
    ∀ (ι : Type v) [Fintype ι] (c : ι → C(Round,B)),
    Function.Injective (fun z : ι × Round => c z.1 z.2) →
    (∀ b, b ∈ bdry ↔ ∃ i x, c i x = b) →
    ∃ (n : ℕ) (σ : Fin n → C(I × I,B)),
      ∀ W : ∀ {x y : B}, Path x y → ZMod 2,
      (∑ i, W (circuit.map (c i).continuous)) =
      ∑ j, (W (leg₀.map (σ j).continuous) + W (leg₁.map (σ j).continuous) +
        W (hypotenuse.map (σ j).continuous))

private def linearHomotopy {x y : I × I} (a b : Path x y) : a.Homotopy b where
  toFun z := (Set.Icc.convexComb (a z.2).1 (b z.2).1 z.1,
              Set.Icc.convexComb (a z.2).2 (b z.2).2 z.1)
  continuous_toFun := by
    apply Continuous.prodMk
    all_goals unfold Set.Icc.convexComb; fun_prop
  map_zero_left := by intro t; simp
  map_one_left := by intro t; simp
  prop' := by rintro t x (rfl | rfl) <;> simp

theorem triangle_relation {B : Type*} [TopologicalSpace B] (σ : C(I × I,B)) :
    Path.Homotopic.Quotient.mk (hypotenuse.map σ.continuous) =
    (Path.Homotopic.Quotient.mk (leg₀.map σ.continuous)).trans
      (Path.Homotopic.Quotient.mk (leg₁.map σ.continuous)) := by
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans,
    Path.Homotopic.Quotient.mk_map _ σ, Path.Homotopic.Quotient.mk_map _ σ]
  exact congrArg (fun p => Path.Homotopic.Quotient.map p σ)
    (Path.Homotopic.Quotient.eq.mpr ⟨linearHomotopy _ _⟩)

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  (hp : IsCoveringMap p) (s : ∀ x, (p ⁻¹' {x}) ≃ Fin 2)

/-- The singular 1-cochain computed by comparing the transported sheet
zero at each vertex with the chosen sheet zero at the next vertex. -/
def transportBit {x y : B} (a : Path x y) : ZMod 2 :=
  if hp.monodromy (Path.Homotopic.Quotient.mk a) ((s x).symm 0) = (s y).symm 0 then 0 else 1

private theorem two_values {b : B} (z : p ⁻¹' {b}) :
    z = (s b).symm 0 ∨ z = (s b).symm 1 := by
  have h : s b z = 0 ∨ s b z = 1 := by have := (s b z).isLt; omega
  exact h.imp (s b).eq_symm_apply.mpr (s b).eq_symm_apply.mpr

/-- The cocycle equation on every singular triangle. -/
theorem triangle_sum (σ : C(I × I,B)) :
    transportBit hp s (leg₀.map σ.continuous) + transportBit hp s (leg₁.map σ.continuous) +
      transportBit hp s (hypotenuse.map σ.continuous) = 0 := by
  let x := σ (0,0)
  let y := σ (1,0)
  let z := σ (1,1)
  let a := Path.Homotopic.Quotient.mk (leg₀.map σ.continuous)
  let b := Path.Homotopic.Quotient.mk (leg₁.map σ.continuous)
  unfold transportBit
  rw [triangle_relation σ, hp.monodromy_trans_apply]
  by_cases h : hp.monodromy a ((s x).symm 0) = (s y).symm 0
  · rw [if_pos h,h, zero_add,ZModModule.add_self]
  rw [if_neg h]
  have ne := (hp.monodromy_bijective b).injective.ne h
  by_cases h' : hp.monodromy b ((s y).symm 0) = (s z).symm 0
  · rw [if_pos h',if_neg (ne.trans_eq h')]
    decide
  have t := (two_values s _).resolve_left h'
  have u := (two_values s _).resolve_right (ne.trans_eq t)
  rw [if_neg h',if_pos u]
  decide

end SurfaceConcordance.FamilyParity
