module

public import Formal.Setup
public import Formal.Retraction

@[expose] public section
noncomputable section
namespace Niu

open scoped Manifold ContDiff
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M]
    [IsManifold 𝓘(ℝ,Euc4) ∞ M]

namespace Setup
variable {q : M} (w : Setup q) (o : Orientation M)

def L : T o w.d.act →* B :=
  w.d.L o w.I w.center w.iso w.cocpt (w.b.toRadial w.normal)

variable [T2Space M]

def J : B →* T o w.d.act := w.a.J w.s o w.I

theorem LJ : Function.LeftInverse (w.L o) (w.J o) :=
  w.a.LJ w.s o w.I w.center w.iso w.cocpt w.normal w.b (fun _ => rfl)

end Setup
end Niu
