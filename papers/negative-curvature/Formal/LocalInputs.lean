module

public import Niu
public import Formal.LocalCylinder

@[expose] public section
noncomputable section
open Set ContDiff

namespace Niu

/-- E3, straightening the side of the cylinder relative to both ends,
including their corners. The output need not preserve time. -/
def E3Side : Prop := ∀ f : RS, (∃ Q : VCylMap, TubePseudo f Q) →
  ∃ Q : VCylMap, TubePseudo f Q ∧ SideCollar Q

/-- The increasing order on ℕ is the increasing order of k = n+4.
This product is in the actual group of diffeomorphisms, before quotienting. -/
def word (δ : ℕ → RS) (a : A) : RS :=
  ((a.toAdd.support.sort (· ≤ ·)).map fun n => δ n ^ a.toAdd n).prod

/-- E5. Local topological independence for ordered words, relative to the side. -/
def E5 (δ : ℕ → RS) : Prop :=
  ∀ a : A, (∃ p : unitInterval → ↥Rel, p 0 = (word δ a).val ∧ p 1 = 1 ∧ RelJoint p) →
    a.toAdd = 0

/-- E6 with boundary fixed pointwise. The witness is a smooth cylinder map of V. -/
def E6raw (δ : ℕ → RS) : Prop :=
  ∀ n : ℕ, ∃ Q : VCylMap, TubePseudo (δ n) Q

/-- Intermediate collar-fixed cylinder version. -/
def E6 (δ : ℕ → RS) : Prop :=
  ∀ n : ℕ, ∃ Q : VCylMap, TubePseudo (δ n) Q ∧ SideCollar Q

end Niu
