module

public import Formal.Torelli

@[expose] public section
noncomputable section
namespace Niu

open scoped Manifold ContDiff

/-- E7 specialized to closed oriented real four-manifolds. This is the
rigidity consequence. The splitting theorem is one step of its derivation. -/
def E7 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [CompactSpace M] [ChartedSpace Euc4 M]
    [IsManifold 𝓘(ℝ,Euc4) ∞ M] (_o : Orientation M) (q : M),
    HasNegativeCurvature M → Finite (Outer (FundamentalGroup M q))

end Niu
