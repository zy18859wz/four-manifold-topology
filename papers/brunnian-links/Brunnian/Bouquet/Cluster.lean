module

public import Brunnian.Bouquet.Round

/-!
# A bouquet of higher spheres

The basepoint is the constant pole. At most one coordinate is allowed
to leave the pole. An empty index set gives a singleton.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Appendix

abbrev Cluster (n m : ℕ) :=
  {f : Fin (m-1) → S (n+1) // ∀ i j, f i ≠ pole (n+1) → f j ≠ pole (n+1) → i = j}

def clusterBase (n m : ℕ) : Cluster n m :=
  ⟨fun _ => pole (n+1),fun _ _ h => (h rfl).elim⟩

@[simp] theorem clusterBase_apply {n m : ℕ} (i : Fin (m-1)) :
    (clusterBase n m).val i = pole (n+1) := rfl

end Brunnian.Bouquet
