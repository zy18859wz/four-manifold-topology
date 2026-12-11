import SurfaceConcordance.RegularCoincidences

/-! Relative approximation inputs on ordinary smooth maps. These have no track,
cover, label, bordism, surface-dimension or parity terms. The perturbation is
supported away from all domain faces. See docs/Relative-approximation.md. -/
noncomputable section
namespace SurfaceConcordance.External
open Set Topology
open scoped Manifold ContDiff
variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]
  (J : ModelWithCorners ℝ E H) (J' : ModelWithCorners ℝ F K)

/-- Relative Whitney approximation with pointwise open control. The possibly
nonsmooth locus and the allowed perturbations are interior to both manifolds. -/
axiom relative_smoothing [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] [T2Space N]
    [SecondCountableTopology M] [SecondCountableTopology N] [IsManifold J ∞ M] [IsManifold J' ∞ N]
    (a : C(M,N)) (C V : Set M) (Ω : Set (M × N))
    (closed : IsClosed C) (opened : IsOpen V) (cv : C ⊆ V) (smooth : ContMDiffOn J J' ∞ a V)
    (control : IsOpen Ω) (inside : ∀ z, (z,a z) ∈ Ω)
    (free : ∀ z ∉ interior C, J.IsInteriorPoint z ∧ J'.IsInteriorPoint (a z)) :
    ∃ b : C(M,N), ContMDiff J J' ∞ b ∧ Set.EqOn b a C ∧ ∀ z, (z,b z) ∈ Ω

/-- Relative two-point, order-zero multijet transversality. The constraint on
the source coordinates is equality of their interval parameters. A pair of
frozen inputs is required to be regular where both inputs lie in V. -/
axiom relative_two_point [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] [T2Space N]
    [SecondCountableTopology M] [SecondCountableTopology N] [IsManifold J ∞ M] [IsManifold J' ∞ N]
    (a : C(I × M,N)) (C V : Set (I × M)) (Ω : Set ((I × M) × N))
    (ha : ContMDiff ((𝓡∂ 1).prod J) J' ∞ a) (closed : IsClosed C) (opened : IsOpen V)
    (cv : C ⊆ V) (control : IsOpen Ω) (inside : ∀ z, (z,a z) ∈ Ω)
    (free : ∀ z ∉ interior C, ((𝓡∂ 1).prod J).IsInteriorPoint z ∧ J'.IsInteriorPoint (a z))
    (fixed : ∀ z : I × M × M, 0 < z.1 → z.1 < 1 → (z.1,z.2.1) ∈ V → (z.1,z.2.2) ∈ V →
      z.2.1 ≠ z.2.2 → a (z.1,z.2.1) = a (z.1,z.2.2) →
      NormalSurjective (J.prod J) J' (fun w => a (z.1,w.1)) (fun w => a (z.1,w.2)) z.2) :
    ∃ b : C(I × M,N), ContMDiff ((𝓡∂ 1).prod J) J' ∞ b ∧ Set.EqOn b a C ∧
      (∀ z, (z,b z) ∈ Ω) ∧ ∀ z : I × M × M, 0 < z.1 → z.1 < 1 →
      z.2.1 ≠ z.2.2 → J.IsInteriorPoint z.2.1 → J.IsInteriorPoint z.2.2 →
      J'.IsInteriorPoint (b (z.1,z.2.1)) → b (z.1,z.2.1) = b (z.1,z.2.2) →
      NormalSurjective ((𝓡∂ 1).prod (J.prod J)) J'
        (fun w => b (w.1,w.2.1)) (fun w => b (w.1,w.2.2)) z
end SurfaceConcordance.External
