import SurfaceConcordance.RelativeApproximation
/-! External results on ordinary finite dimensional manifolds. See
docs/SingleApproximation.md for the sources and formulation changes. -/
noncomputable section
namespace SurfaceConcordance.External
open Set Topology
open scoped Manifold ContDiff
/-- Local equiconnectedness by radial contraction in a local addition. -/
axiom short_paths (E N : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N] :
    ∃ U : Set (N × N), IsOpen U ∧ (∀ x, (x,x) ∈ U) ∧
      ∃ h : C(I × U,N), (∀ z : U, h (0,z) = z.val.1) ∧
        (∀ z : U, h (1,z) = z.val.2) ∧
        ∀ (z : U) (r : I), z.val.1 = z.val.2 → h (r,z) = z.val.1

/-- Relative 2-point, 0-jet transversality to the target diagonal. Perturbations
are only needed at interior source points with interior target values. -/
axiom relative_pair {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
  [ChartedSpace H M] [ChartedSpace K N]
  (J : ModelWithCorners ℝ E H) (J' : ModelWithCorners ℝ F K)
  [IsManifold J ∞ M] [IsManifold J' ∞ N]
    (a : C(M,N)) (C V : Set M) (Ω : Set (M × N))
    (ha : ContMDiff J J' ∞ a) (closed : IsClosed C) (opened : IsOpen V) (cv : C ⊆ V)
    (inj : Set.InjOn a V) (control : IsOpen Ω) (inside : ∀ z, (z,a z) ∈ Ω)
    (free : ∀ z ∉ interior C, J.IsInteriorPoint z ∧ J'.IsInteriorPoint (a z)) :
    ∃ b : C(M,N), ContMDiff J J' ∞ b ∧ Set.EqOn b a C ∧ (∀ z, (z,b z) ∈ Ω) ∧
      ∀ z : M × M, z.1 ≠ z.2 → J.IsInteriorPoint z.1 → J.IsInteriorPoint z.2 →
        J'.IsInteriorPoint (b z.1) → b z.1 = b z.2 →
        NormalSurjective (J.prod J) J' (b ∘ Prod.fst) (b ∘ Prod.snd) z
end SurfaceConcordance.External
