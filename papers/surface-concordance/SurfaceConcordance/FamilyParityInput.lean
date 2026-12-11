import SurfaceConcordance.FamilyParityChain
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Linarith

/-! External input B1. The boundary of the ordinary mod-two relative
fundamental class of a compact surface is the fundamental class of its
boundary. Here the ambient degree-one group is the free mod-two vector
space on the singular 1-simplices. Nothing about a covering, monodromy,
track, double locus or label is part of this theorem. -/
noncomputable section
namespace SurfaceConcordance.FamilyParity
open scoped Classical
universe u v

/-- The finite-coordinate standard real simplex with its subspace topology. -/
abbrev Triangle := ↥(stdSimplex ℝ (Fin 3))

/-- On 0 ≤ t ≤ s ≤ 1 this is (1-s,s-t,t). On the whole square it is
the composition with retraction (s,t) ↦ (max s t,t). -/
def triangleMap : C(I × I,Triangle) := by
  let c (z : I × I) : Fin 3 → ℝ :=
    ![1 - max (z.1 : ℝ) (z.2 : ℝ), max (z.1 : ℝ) (z.2 : ℝ) - (z.2 : ℝ), (z.2 : ℝ)]
  have hmem (z : I × I) : c z ∈ stdSimplex ℝ (Fin 3) := by
    constructor
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr (max_le z.1.property.2 z.2.property.2)
      · exact sub_nonneg.mpr (le_max_right _ _)
      · exact z.2.property.1
    · rw [Fin.sum_univ_three]
      change 1 - max (z.1:ℝ) (z.2:ℝ) + (max (z.1:ℝ) (z.2:ℝ) - (z.2:ℝ)) + (z.2:ℝ) = 1
      linarith
  have hcont : Continuous c := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [c] <;> fun_prop
  exact ⟨fun z => ⟨c z,hmem z⟩,hcont.subtype_mk _⟩

def edge01 := triangleMap.comp leg₀.toContinuousMap
def edge12 := triangleMap.comp leg₁.toContinuousMap
def edge02 := triangleMap.comp hypotenuse.toContinuousMap

theorem edge01_coordinates (t : I) : (edge01 t).val = ![1 - (t : ℝ),(t : ℝ),0] := by
  change ![1 - max (t:ℝ) ((0:I):ℝ), max (t:ℝ) ((0:I):ℝ) - ((0:I):ℝ), ((0:I):ℝ)] = _
  simp [max_eq_left t.property.1]

theorem edge12_coordinates (t : I) : (edge12 t).val = ![0,1 - (t : ℝ),(t : ℝ)] := by
  change ![1 - max ((1:I):ℝ) (t:ℝ), max ((1:I):ℝ) (t:ℝ) - (t:ℝ), (t:ℝ)] = _
  simp [max_eq_left t.property.2]

theorem edge02_coordinates (t : I) : (edge02 t).val = ![1 - (t : ℝ),0,(t : ℝ)] := by
  change ![1 - max (t:ℝ) (t:ℝ), max (t:ℝ) (t:ℝ) - (t:ℝ), (t:ℝ)] = _
  simp

/-- Singular 1-chains with mod-2 coefficients. -/
abbrev OneChains (B : Type*) [TopologicalSpace B] := C(I,B) →₀ ZMod 2

variable {B : Type u} [TopologicalSpace B]

def generator (a : C(I,B)) : OneChains B := Finsupp.single a 1

/-- Over Z/2 the three alternating signs are all plus. -/
def triangleBoundary (σ : C(Triangle,B)) : OneChains B :=
  generator (σ.comp edge01) + generator (σ.comp edge12) + generator (σ.comp edge02)

/-- Category B, classical. Hatcher, Algebraic Topology §3.3, pp. 253–254
and Exercise 31, combined with exactness of the singular pair sequence.
The parametrizations exhaust the boundary without overlaps. A finite sum
of the three faces of singular triangles equals the boundary-circle chain
in the ambient space. See docs/FamilyParity.md. -/
axiom modTwoBoundary (B : Type u) [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (bdry : Set B) (man : SurfaceBoundary B bdry)
    (ι : Type v) [Fintype ι] (c : ι → C(Round,B))
    (inj : Function.Injective (fun z : ι × Round => c z.1 z.2))
    (exh : ∀ b, b ∈ bdry ↔ ∃ i x, c i x = b) :
    ∃ (n : ℕ) (σ : Fin n → C(Triangle,B)),
      (∑ i, generator ((c i).comp circuit.toContinuousMap)) =
        ∑ j, triangleBoundary (σ j)

def evaluate (W : ∀ {x y : B}, Path x y → ZMod 2) : OneChains B →+ ZMod 2 :=
  Finsupp.liftAddHom fun a : C(I,B) =>
    AddMonoidHom.mulRight (W (⟨a,rfl,rfl⟩ : Path (a 0) (a 1)))

theorem evaluate_path (W : ∀ {x y : B}, Path x y → ZMod 2) {x y : B} (a : Path x y) :
    evaluate W (generator a.toContinuousMap) = W a := by
  rcases a with ⟨a,rfl,rfl⟩
  rw [evaluate,generator,Finsupp.liftAddHom_apply_single]
  exact one_mul _

private theorem evaluate_comp (W : ∀ {x y : B}, Path x y → ZMod 2)
    {T : Type*} [TopologicalSpace T] (f : C(T,B)) {x y : T} (a : Path x y) :
    evaluate W (generator (f.comp a.toContinuousMap)) = W (a.map f.continuous) :=
  evaluate_path W (a.map f.continuous)

/-- The cochain-testing formulation used by the parity proof follows
by applying a genuine additive homomorphism to the chain identity. -/
theorem surfaceFundamentalClass : SurfaceFundamentalClass.{u,v} := by
  intro B tB cB hB bdry man ι fi c inj exh
  obtain ⟨n,σ,h⟩ := modTwoBoundary B bdry man ι c inj exh
  refine ⟨n,fun j => (σ j).comp triangleMap,?_⟩
  intro W
  have h' := congrArg (evaluate W) h
  rw [map_sum,map_sum] at h'
  apply Eq.trans _ (h'.trans _)
  · exact Finset.sum_congr rfl (fun i _ => (evaluate_comp W (c i) circuit).symm)
  · apply Finset.sum_congr rfl
    intro i _
    rw [triangleBoundary,map_add,map_add]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (evaluate_comp W ((σ i).comp triangleMap) leg₀)
        (evaluate_comp W ((σ i).comp triangleMap) leg₁))
      (evaluate_comp W ((σ i).comp triangleMap) hypotenuse)

end SurfaceConcordance.FamilyParity
