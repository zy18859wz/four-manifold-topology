module

public import Niu

@[expose] public section
noncomputable section
namespace Niu

open Bundle VectorField
open scoped Manifold ContDiff

/-- The Euclidean model with empty boundary. -/
abbrev Euc4 := EuclideanSpace ℝ (Fin 4)

local notation "I₄" => 𝓘(ℝ, Euc4)

variable (M : Type) [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold I₄ ∞ M]

/-- Smooth positive definite symmetric metric on the tangent bundle. -/
abbrev SmoothMetric :=
  ContMDiffRiemannianMetric I₄ ∞ Euc4 (fun x : M => TangentSpace I₄ x)

/-- A section, without a regularity condition until evaluated on a chart. -/
abbrev Field4 := ∀ x : M, TangentSpace I₄ x

variable {M}

/-- The convention is ∇_U∇_V Z - ∇_V∇_U Z - ∇_[U,V] Z. -/
def riemann4 (g : SmoothMetric M) (U V Z : Field4 M) (x : M) : TangentSpace I₄ x :=
  letI : RiemannianBundle (fun x : M => TangentSpace I₄ x) := ⟨g.toRiemannianMetric⟩
  let cov := CovariantDerivative.leviCivitaConnection I₄ M
  cov (fun y => cov Z y (V y)) x (U x) -
    cov (fun y => cov Z y (U y)) x (V x) - cov Z x (mlieBracket I₄ U V x)

/-- Test each plane by orthonormal vector fields at the point, with smooth
extensions on an arbitrary open neighborhood. Tangent vectors extend in a
local bundle chart. There is no global frame or constant curvature requirement. -/
def SectionalTest (g : SmoothMetric M) (P : ℝ → Prop) : Prop :=
  ∀ (x : M) (s : Set M), IsOpen s → x ∈ s → ∀ (U V : Field4 M),
    ContMDiffOn I₄ ((I₄).prod I₄) ∞ (T% U) s →
    ContMDiffOn I₄ ((I₄).prod I₄) ∞ (T% V) s →
    g.inner x (U x) (U x) = 1 → g.inner x (V x) (V x) = 1 →
    g.inner x (U x) (V x) = 0 →
    P (g.inner x (riemann4 g U V V x) (U x))

def NegativeSectional (g : SmoothMetric M) : Prop := SectionalTest g (fun k => k < 0)

variable (M) in
def HasNegativeCurvature : Prop := ∃ g : SmoothMetric M, NegativeSectional g

end Niu
