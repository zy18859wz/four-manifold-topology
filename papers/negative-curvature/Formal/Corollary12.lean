module

public import Formal.Injections
public import Formal.RigidityInput

@[expose] public section
noncomputable section
namespace Niu

open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M]
    [IsManifold 𝓘(ℝ,Euc4) ∞ M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [CompactSpace M]

theorem finite_index (seven : E7) (o : Orientation M) (q : M)
    (hn : HasNegativeCurvature M) :
    Finite (smAction o (based q)).range ∧ Finite (topAction o (based q)).range ∧
    (smAction o (based q)).ker.FiniteIndex ∧ (topAction o (based q)).ker.FiniteIndex := by
  let := seven M o q hn
  exact ⟨inferInstance, inferInstance, Subgroup.finiteIndex_ker _, Subgroup.finiteIndex_ker _⟩

/-- Corollary 1.2. Finiteness of each image suffices for Schreier's argument. -/
theorem corollary12 (two : E2) (three : E3Tube) (four : E4)
    (five : ∃ δ, E5 δ) (seven : E7)
    (o : Orientation M) (q : M) (hn : HasNegativeCurvature M) :
    (¬ Group.FG (SmoothMCG o)) ∧ (¬ Group.FG (TopMCG o)) := by
  obtain ⟨ha,hb,_,_⟩ := finite_index seven o q hn
  obtain ⟨_,_,hs,ht⟩ := ranks two three four o q hn five
  exact ⟨ambient_not_fg (smAction o (based q)) hs,
    ambient_not_fg (topAction o (based q)) ht⟩

end Niu
