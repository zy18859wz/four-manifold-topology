module

public import Brunnian.Realization.Summand
public import Brunnian.Association.Main

/-!
# Realization on a connected sum with a simply connected summand

Regroup the summands with the closed ambient manifold unchanged. Realize
the desired action on one half of the double, extend it to the double,
move the fixed disk to the prescribed cut and extend across the summand.
-/

@[expose] public section
noncomputable section
namespace Brunnian

theorem standard_realization (t : OneHandlebodyGroups) (D : Disks.Parametrized)
    (p : ExcisionInputs) (r : SmoothReplacement) (b : SupportedBoundaryGerm)
    (m : MorseInputs) (u : Basis.SumGroups) : Basis.RealizeAutomorphisms := by
  intro s N X hn sc cx h v α
  obtain ⟨J,hJ,⟨d⟩⟩ := WithHandles.separate r D b hn cx h
  exact Realization.summand t D p (standard_paste b) m u v hJ hn sc cx d α

end Brunnian
