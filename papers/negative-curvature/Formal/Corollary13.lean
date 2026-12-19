module

public import Formal.Injections
public import Formal.RealAtlas

@[expose] public section
noncomputable section
namespace Niu

open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [CompactSpace M] [ChartedSpace EucC2 M] [IsManifold 𝓘(ℂ,EucC2) ∞ M]
    (two : E2) (three : E3Tube) (four : E4) (five : ∃ δ, E5 δ)

include two three four five in
/-- Both conclusions on any given compatible smooth realization. -/
theorem complex_ranks (eight : E8Metric) (hc : ComplexHyperbolic M)
    [ChartedSpace Euc4 M] [IsManifold 𝓘(ℝ,Euc4) ∞ M] (hr : RealCompatible M)
    (o : Orientation M) (q : M) :
    (¬ FiniteDimensional ℚ (HOne (S o (based q)))) ∧
    (¬ FiniteDimensional ℚ (HOne (T o (based q)))) := by
  obtain ⟨a,b,_⟩ := ranks two three four o q (negative_of_ch eight hc hr) five
  exact ⟨a,b⟩

include two three four five in
/-- Corollary 1.3, with existence of the real structure and orientation. -/
theorem corollary13 (orient : E8Orientation) (eight : E8Metric)
    (hc : ComplexHyperbolic M) (q : M) :
    ∃ (_ : ChartedSpace Euc4 M) (_ : IsManifold 𝓘(ℝ,Euc4) ∞ M) (o : Orientation M),
      RealCompatible M ∧ HasNegativeCurvature M ∧
      (¬ FiniteDimensional ℚ (HOne (S o (based q)))) ∧
      (¬ FiniteDimensional ℚ (HOne (T o (based q)))) := by
  obtain ⟨a,s,hr,⟨o⟩,hn⟩ := realization_of_ch orient eight hc
  exact ⟨a,s,o,hr,hn,complex_ranks two three four five eight hc hr o q⟩

include two three four five in
theorem corollary13_fake (orient : E8Orientation) (eight : E8Metric) (ball : E8BallQuotient)
    (hf : FakeProjectivePlane M) (q : M) :
    ∃ (_ : ChartedSpace Euc4 M) (_ : IsManifold 𝓘(ℝ,Euc4) ∞ M) (o : Orientation M),
      RealCompatible M ∧ HasNegativeCurvature M ∧
      (¬ FiniteDimensional ℚ (HOne (S o (based q)))) ∧
      (¬ FiniteDimensional ℚ (HOne (T o (based q)))) :=
  corollary13 two three four five orient eight (ball M hf) q

end Niu
