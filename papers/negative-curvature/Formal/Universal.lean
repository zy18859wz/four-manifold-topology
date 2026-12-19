module

public import Formal.PathAction
public import Formal.PathLift
public import Formal.Small
public import Formal.BaseChange

@[expose] public section
noncomputable section
namespace Niu

namespace Paths

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
    [ConnectedSpace M]

/-- The actual marked universal covering. All data including the
monodromy identification are constructed from homotopy classes of paths. -/
def deck (q : M) : Deck (FundamentalGroup M q) M (Point q) where
  p := Point.pt
  ρ := action q
  cov := covering (manifold_basis M) q
  onto y := by
    let _ := manifold_path M
    exact ⟨⟨y,⟦PathConnectedSpace.somePath q y⟧⟩,rfl⟩
  universal := simply_connected (manifold_basis M) q
  localPath := locallyPathConnected (manifold_basis M) q
  fiber := fibers
  free := free
  hausdorff := inferInstance

theorem marked (q : M) : Marked q (deck q) := by
  refine ⟨origin q,rfl,?_⟩
  intro l b h₀ hp
  exact (ends (manifold_basis M) q q l b h₀ hp).trans (action_origin l).symm

end Paths

/-- All of the original covering interface is a theorem. -/
theorem coveringInput : E1 where
  cover _M _ _ _ _ _ q := ⟨Paths.Point q, inferInstance, Paths.deck q, Paths.marked q⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
    [ConnectedSpace M]

/-- The canonical outer action, computed using the path cover. -/
def based (q : M) : Action (FundamentalGroup M q) M := (Paths.deck q).act

theorem based_formula (q : M) : BaseChange q (based q) := (Paths.marked q).compare

end Niu
