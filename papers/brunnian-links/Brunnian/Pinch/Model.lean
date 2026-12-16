module

public import Brunnian.Bouquet.Round
public import Brunnian.Bouquet.GraphCircle
public import Brunnian.Appendix.Meridians

/-!
# The target circle loops for the parallel unlink
-/

@[expose] public section
noncomputable section
namespace Brunnian.Pinch
open Bouquet unitInterval

variable {m : ℕ}

def roseLoop (i : Fin m) : Path (Wedge.base () (Fin m) ()) (Wedge.base () (Fin m) ()) :=
  ⟨(Wedge.loop () i).comp Wedge.turn, by simp, by simp⟩

@[simp] theorem roseLoop_apply (i : Fin m) (t : I) :
    roseLoop i t = Wedge.loop () i (Wedge.turn t) := rfl

end Brunnian.Pinch
