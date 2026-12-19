module

public import Formal.Setup
public import Formal.ImplantSmooth

@[expose] public section
noncomputable section
namespace Niu

open scoped Manifold ContDiff
local notation "JM" => 𝓘(ℝ,Euc4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold JM ∞ M]
    [T2Space M] [CompactSpace M]

namespace Setup
variable {q : M} (w : Setup q)

omit [CompactSpace M] in
theorem smooth_patch : SmoothPatch w.a.embed (w.d.p ∘ w.a.τ) where
  toPatch := w.a.patch
  loc := w.loc
  compat z := (w.a.embed_proj z).symm

end Setup

end Niu
