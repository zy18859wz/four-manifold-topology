import SurfaceConcordance.GenericTracks
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Classical relative multijet and local rank theorems, in arbitrary dimensions.
See docs/Jet.md for the jet submanifolds and the relative support argument. -/
noncomputable section
namespace SurfaceConcordance
open Set Manifold Topology Filter
open scoped Manifold ContDiff
namespace Jet

variable {E F H K M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    (J : ModelWithCorners ℝ E H) (K' : ModelWithCorners ℝ F K)

def graph (b : M × I → N) (z : M × I) := (b z,z.2)

def verticalRank (b : M × I → N) (z : M × I) : ℕ :=
  Module.finrank ℝ (LinearMap.range (mfderiv J K' (fun x => b (x,z.2)) z.1).toLinearMap)

/-- The necessary dimension bounds at rank strata and triple coincidences
and the normal derivative condition at double coincidences. The only
requested configurations have a common parameter outside the fixed set. -/
def RegularOff (C : Set I) (b : M × I → N) : Prop :=
  (∀ z : M × I, z.2 ∉ C →
    let r := verticalRank J K' b z
    (Module.finrank ℝ E - r) * (Module.finrank ℝ F - r) ≤ Module.finrank ℝ E + 1) ∧
  (∀ u v : M × I, u.2 ∉ C → u ≠ v → graph b u = graph b v →
    NormalSurjective ((J.prod (𝓡∂ 1)).prod (J.prod (𝓡∂ 1))) (K'.prod (𝓡∂ 1))
      (graph b ∘ Prod.fst) (graph b ∘ Prod.snd) (u,v)) ∧
  (∀ u v w : M × I, u.2 ∉ C → u ≠ v → u ≠ w → v ≠ w →
    graph b u = graph b v → graph b u = graph b w →
    2 * Module.finrank ℝ F ≤ 3 * Module.finrank ℝ E + 1)
end Jet

namespace External
variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]
  (J : ModelWithCorners ℝ E H) (K' : ModelWithCorners ℝ F K)

/-- Simultaneous relative multijet transversality, for rank strata and
two- and three-point diagonals, also after projecting the product target.
The frozen times are excluded from every incidence condition. -/
axiom relative_product_multijet [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [IsManifold J ∞ M] [IsManifold K' ∞ N]
    [BoundarylessManifold J M] [BoundarylessManifold K' N]
    {G L P : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [TopologicalSpace L] [TopologicalSpace P]
    [ChartedSpace L P] [T2Space P] [SecondCountableTopology P]
    (J'' : ModelWithCorners ℝ G L) [IsManifold J'' ∞ P] [BoundarylessManifold J'' P]
    [CompactSpace M] (a : C(M × I,N × P)) (C : Set I) (Ω : Set ((M × I) × N × P))
    (smooth : ContMDiff (J.prod (𝓡∂ 1)) (K'.prod J'') ∞ a)
    (closed : IsClosed C) (lo : 0 ∈ interior C) (hi : 1 ∈ interior C)
    (control : IsOpen Ω) (inside : ∀ z, (z,a z) ∈ Ω) :
    ∃ b : C(M × I,N × P), ContMDiff (J.prod (𝓡∂ 1)) (K'.prod J'') ∞ b ∧
      (∀ z : M × I, z.2 ∈ C → b z = a z) ∧ (∀ z, (z,b z) ∈ Ω) ∧
      Jet.RegularOff J K' C (Prod.fst ∘ b) ∧ Jet.RegularOff J (K'.prod J'') C b

/-- The ordinary rank theorem at interior points, with a fixed choice of
a complement of the correct dimension. Positive source dimension allows
a linear normal form in models whose interiors do not contain zero. -/
axiom interior_rank [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Nontrivial E]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [IsManifold J ∞ M] [IsManifold K' ∞ N]
    (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (dim : Module.finrank ℝ E + Module.finrank ℝ D = Module.finrank ℝ F)
    (a : M → N) (x : M) (source : J.IsInteriorPoint x) (target : K'.IsInteriorPoint (a x))
    (smooth : ∀ᶠ y in 𝓝 x, ContMDiffAt J K' ∞ a y)
    (injective : Function.Injective (mfderiv J K' a x)) :
    IsImmersionAtOfComplement D J K' ∞ a x

end External
end SurfaceConcordance
