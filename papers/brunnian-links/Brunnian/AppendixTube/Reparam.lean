module

public import Brunnian.AppendixTube.Embedding
public import Brunnian.Framing.Change

/-!
# Smoothness under changes of framing

Two-sided smoothness on the open image and the smooth embedding
condition are equivalent for these tube charts. In particular all
of the framing changes preserve smoothness of the tubes.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Framing
open Appendix AppendixTube

variable {n m : ℕ} {L : Link n m} {T : Tubes L}

theorem coordinates_iff : ChartSmooth T ↔ T.Smooth :=
  ⟨T.smooth_of_inverse,coordinates⟩

theorem change_embedding (h : T.Smooth) (a : Fin m → Frame n) :
    (change T a).Smooth :=
  coordinates_iff.mp (change_smooth (coordinates h) a)

end Brunnian.Framing
