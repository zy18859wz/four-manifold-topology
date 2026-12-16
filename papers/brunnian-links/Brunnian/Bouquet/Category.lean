module

public import Brunnian.Bouquet.CategoryProduct

/-!
# The normalized category of the unlink model

Every nonempty link gives at least one circle. The proof includes the
one-component case, where there are no higher spheres.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Appendix ContinuousMap

variable {n m : ℕ} {X : Type} [TopologicalSpace X]

theorem Wedge.category_one {x : X} (h : TwoPatches x) {ι : Type} [Finite ι] (i : ι) :
    CategoryOne (Wedge x ι) :=
  h.wedge.categoryOne (Wedge.noncontractible x i)

theorem wedge_category_one (n : ℕ) (hm : 0 < m) :
    CategoryOne (Wedge (clusterBase n m) (Fin m)) :=
  Wedge.category_one (cluster_patches n m) ⟨0,hm⟩

theorem category_one_of_wedge (hm : 0 < m)
    (e : X ≃ₕ Wedge (clusterBase n m) (Fin m)) : CategoryOne X :=
  categoryOne_pull e (wedge_category_one n hm)

theorem category_one_of_outside (disks : FiniteDiskTheorem) (hm : 0 < m)
    {L U : Link n m} (hU : U.IsUnlink) (ht : L.TopologicallyIsotopic U)
    (e : ↥(outside n m) ≃ₕ Wedge (clusterBase n m) (Fin m)) : CategoryOne L.Complement := by
  obtain ⟨g⟩ := outside_homeo disks hU ht
  exact category_one_of_wedge hm (g.toHomotopyEquiv.trans e)

end Brunnian.Bouquet
