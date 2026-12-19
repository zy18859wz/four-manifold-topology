module

public import Formal.Curvature
public import Formal.Orientation

@[expose] public section
noncomputable section
namespace Niu

open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff

/-- Complex dimension two, with its usual Hermitian norm. -/
abbrev EucC2 := EuclideanSpace ℂ (Fin 2)
abbrev ComplexBall := ↥(Metric.ball (0 : EucC2) 1)

local notation "IC" => 𝓘(ℂ, EucC2)
local notation "IR" => 𝓘(ℝ, Euc4)

/-- Projectivization of a complex linear transformation preserving the
signature (2,1) Hermitian form in homogeneous coordinates. -/
def IsPU21 (f : ComplexBall ≃ₜ ComplexBall) : Prop :=
  ∃ A : (EucC2 × ℂ) ≃ₗ[ℂ] (EucC2 × ℂ),
    (∀ u, ‖(A u).1‖ ^ 2 - ‖(A u).2‖ ^ 2 = ‖u.1‖ ^ 2 - ‖u.2‖ ^ 2) ∧
    ∀ z : ComplexBall, ∃ a : ℂ, a ≠ 0 ∧ A (z.val, 1) = a • ((f z).val, 1)

/-- Affine representatives with the ith coordinate normalized to one. -/
def projectiveChart : Fin 3 → EucC2 → (Fin 3 → ℂ)
  | 0, z => ![1, z 0, z 1]
  | 1, z => ![z 0, 1, z 1]
  | 2, z => ![z 0, z 1, 1]

variable (M : Type) [TopologicalSpace M]

/-- Actual singular homology of the underlying space, with rational coefficients. -/
abbrev BettiSpace (n : ℕ) :=
  ((singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) n).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of M)

variable [ChartedSpace EucC2 M]

/-- A ball quotient as a complex manifold. The covering is locally biholomorphic.
Proper discontinuity is stated by finiteness of the transporters of compact sets.
For closed surfaces cocompactness follows from compactness of the quotient M. -/
def ComplexHyperbolic : Prop :=
  ∃ (Γ : Subgroup (ComplexBall ≃ₜ ComplexBall)) (p : EucC2 → M),
    (∀ h ∈ Γ, IsPU21 h) ∧
    (∀ h ∈ Γ, ∀ n : ℕ, 0 < n → h ^ n = 1 → h = 1) ∧
    (∀ K : Set ComplexBall, IsCompact K →
      {h : ↥Γ | ∃ z ∈ K, h.val z ∈ K}.Finite) ∧
    (∀ z ∈ Metric.ball (0 : EucC2) 1, IsLocalDiffeomorphAt IC IC ∞ p z) ∧
    Function.Surjective (fun z : ComplexBall => p z.val) ∧
    IsCoveringMap (fun z : ComplexBall => p z.val) ∧
    ∀ z w : ComplexBall, p z.val = p w.val ↔ ∃ h : ↥Γ, h.val z = w

/-- The bijection from projective points is biholomorphic exactly when it
is locally biholomorphic on the three standard affine charts. No structure
at the zero vector is used. -/
def IsComplexProjectivePlane : Prop :=
  ∃ f : (Fin 3 → ℂ) → M,
    (∀ x : M, ∃ z, z ≠ 0 ∧ f z = x) ∧
    (∀ z w, z ≠ 0 → w ≠ 0 → (f z = f w ↔ ∃ a : ℂ, a ≠ 0 ∧ w = a • z)) ∧
    ∀ (i : Fin 3) (x : EucC2), IsLocalDiffeomorphAt IC IC ∞ (f ∘ projectiveChart i) x

/-- Used on a closed connected complex surface. Finite-dimensionality
is explicit because finrank alone would not test vanishing of odd Betti spaces. -/
def FakeProjectivePlane : Prop :=
  ¬ IsComplexProjectivePlane M ∧
  ∀ n : ℕ, Module.Finite ℚ (BettiSpace M n) ∧
    Module.finrank ℚ (BettiSpace M n) = if n = 0 ∨ n = 2 ∨ n = 4 then 1 else 0

/-- The real atlas is the underlying real smooth structure of the complex atlas. -/
def RealCompatible [ChartedSpace Euc4 M] : Prop :=
  ContMDiff 𝓘(ℝ, EucC2) IR ∞ (@id M) ∧ ContMDiff IR 𝓘(ℝ, EucC2) ∞ (@id M)

def NormalizedComplexSectional {N : Type} [TopologicalSpace N] [ChartedSpace Euc4 N]
    [IsManifold IR ∞ N] (g : SmoothMetric N) : Prop :=
  SectionalTest g (fun k => -1 ≤ k ∧ k ≤ -1 / 4)

/-- E8a, reduced to the existence of the integral orientation class. -/
def E8Orientation : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [CompactSpace N] [ChartedSpace EucC2 N] [IsManifold IC ∞ N],
    ComplexHyperbolic N → Nonempty (Orientation N)

/-- E8b. The normalized real sectional curvature bounds on a compatible smooth atlas. -/
def E8Metric : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [CompactSpace N] [ChartedSpace EucC2 N] [IsManifold IC ∞ N]
    [ChartedSpace Euc4 N] [IsManifold IR ∞ N],
    ComplexHyperbolic N → RealCompatible N → ∃ g : SmoothMetric N, NormalizedComplexSectional g

/-- E8c. Ball uniformization of every fake projective plane. -/
def E8BallQuotient : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [CompactSpace N] [ChartedSpace EucC2 N] [IsManifold IC ∞ N],
    FakeProjectivePlane N → ComplexHyperbolic N

variable {M} [ht : T2Space M] [hs : SecondCountableTopology M] [hc : ConnectedSpace M]
  [hk : CompactSpace M] [hm : IsManifold IC ∞ M]

include ht hs hc hk hm

theorem negative_of_ch [ChartedSpace Euc4 M] [IsManifold IR ∞ M]
    (h : E8Metric) (hch : ComplexHyperbolic M) (hr : RealCompatible M) :
    HasNegativeCurvature M := by
  obtain ⟨g, hg⟩ := h M hch hr
  refine ⟨g, ?_⟩
  intro x s ho hx U V hU hV hu hv huv
  exact lt_of_le_of_lt (hg x s ho hx U V hU hV hu hv huv).2 (by norm_num)

end Niu
