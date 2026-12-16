module

public import Brunnian.Bouquet.Category
public import Brunnian.Bouquet.Main
public import Brunnian.Appendix.Main

/-!
# Proposition A.1 via the homotopy type of the complement

The categorical open cover and the winding-number obstruction establish
the category condition in every dimension. The dimension restriction
enters exactly at the sufficient direction of corrected Komatsu.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Appendix ContinuousMap

variable {n m : ℕ}

/-- The parallel unlink has category one without a disk uniqueness assumption. -/
theorem parallel_category_one (n : ℕ) (hm : 0 < m) :
    CategoryOne (roundLink n m).Complement := by
  obtain ⟨w⟩ := parallel_wedge n hm
  exact category_one_of_wedge hm w

variable {L U : Link n m}

/-- Topological comparison with a smooth unlink suffices, including for two-spheres. -/
theorem category_one_of_pair (disks : FiniteDiskTheorem) (hm : 0 < m) (hU : U.IsUnlink)
    (e : S (n+2) ≃ₜ S (n+2)) (he : e '' L.support = U.support) :
    CategoryOne L.Complement := by
  obtain ⟨w⟩ := wedge_of_pair disks hm hU e he
  exact category_one_of_wedge hm w

theorem unlink_category_one (disks : FiniteDiskTheorem) (hm : 0 < m) (hU : U.IsUnlink)
    (ht : L.TopologicallyIsotopic U) : CategoryOne L.Complement := by
  obtain ⟨w⟩ := unlink_wedge disks hm hU ht
  exact category_one_of_wedge hm w

/-- Precisely the implication of corrected Komatsu required for this proof. -/
def KomatsuSufficient : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → n ≠ 2 → 1 ≤ m → ∀ L : Link n m,
    L.IsBoundaryLink → CategoryOne L.Complement → L.IsUnlink

theorem komatsu_sufficient (kom : Komatsu) : KomatsuSufficient :=
  fun hn hne hm L hL => (kom hn hne hm L hL).mpr

/-- A smooth boundary link with this homotopy type bounds disjoint smooth disks. -/
theorem boundary_unlink_of_wedge (kom : KomatsuSufficient) (hn : 1 ≤ n)
    (hne : n ≠ 2) (hm : 1 ≤ m) (hL : L.IsBoundaryLink)
    (e : L.Complement ≃ₕ Wedge (clusterBase n m) (Fin m)) : L.IsUnlink :=
  kom hn hne hm L hL (category_one_of_wedge hm e)

/-- A pair homeomorphism yields both topological tests before any use of Komatsu. -/
theorem pair_tests (sg : SmytheGutierrez) (disks : FiniteDiskTheorem)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hU : U.IsUnlink)
    (e : S (n+2) ≃ₜ S (n+2)) (he : e '' L.support = U.support) :
    L.HasMeridionalEpi ∧ CategoryOne L.Complement := by
  have hinv : e.symm '' U.support = L.support := by
    rw [← he, Set.image_image]
    simp
  exact ⟨Link.HasMeridionalEpi.transport e.symm hinv hn ((sg hn hm U).mp hU.boundary),
    category_one_of_pair disks hm hU e he⟩

/-- Only sufficiency of the two criteria is needed once the local meridian data
are known for the given link. -/
theorem unlink_of_meridional_epi (kom : KomatsuSufficient) (disks : FiniteDiskTheorem)
    (hn : 1 ≤ n) (hne : n ≠ 2) (hm : 1 ≤ m) (hU : U.IsUnlink)
    (ht : L.TopologicallyIsotopic U) (sg : L.HasMeridionalEpi → L.IsBoundaryLink)
    (hL : L.HasMeridionalEpi) : L.IsUnlink :=
  kom hn hne hm L (sg hL) (unlink_category_one disks hm hU ht)

/-- The unlabelled pair version includes the empty link. -/
theorem unlink_of_pair (sg : SmytheGutierrez) (kom : KomatsuSufficient)
    (disks : FiniteDiskTheorem) (hn : 1 ≤ n) (hne : n ≠ 2) (hU : U.IsUnlink)
    (e : S (n+2) ≃ₜ S (n+2)) (he : e '' L.support = U.support) : L.IsUnlink := by
  cases m with
  | zero => exact L.empty_unlink
  | succ m =>
    have hm : 1 ≤ m+1 := Nat.succ_pos m
    obtain ⟨epi,cat⟩ := pair_tests sg disks hn hm hU e he
    exact kom hn hne hm L ((sg hn hm L).mpr epi) cat

/-- Proposition A.1 using the explicit wedge model and the sufficient direction
of corrected Komatsu. -/
theorem proposition_A_1_of_wedge (sg : SmytheGutierrez) (kom : KomatsuSufficient)
    (disks : FiniteDiskTheorem) (hn : 1 ≤ n) (hne : n ≠ 2) (hU : U.IsUnlink)
    (ht : L.TopologicallyIsotopic U) : L.SmoothlyIsotopic U := by
  obtain ⟨H,h⟩ := ht
  exact Link.isotopy_of_unlinks disks (unlink_of_pair sg kom disks hn hne hU (H.atTime 1) h) hU

end Brunnian.Bouquet
