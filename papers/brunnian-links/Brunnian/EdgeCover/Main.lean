module

public import Brunnian.EdgeCover.MeridianMap
public import Brunnian.Pinch.Main
public import Brunnian.Bouquet.CategoryAppendix

/-!
# The meridional map and the sufficient recognition criteria

Neither computing the free basis nor mapping it to the rose uses
the boundary-link characterization. Both calculations apply also
to two-spheres. Only the final recognition of smooth spanning disks
requires the exception in Komatsu's theorem.
-/

@[expose] public section
noncomputable section
namespace Brunnian.EdgeCover
open Set Function ContinuousMap FundamentalGroup Bouquet Appendix Pinch

variable {n m : ℕ} {L U : Link n m}

theorem parallel_meridians (n m : ℕ) : Nonempty (MeridianMap (roundLink n m)) := by
  obtain ⟨b,f,h,c⟩ := parallel_map n m
  exact ⟨⟨b,f,h,c⟩⟩

theorem pair_meridians (disks : FiniteDiskTheorem) (hn : 1 ≤ n) (hU : U.IsUnlink)
    (e : S (n+2) ≃ₜ S (n+2)) (he : e '' L.support = U.support) :
    Nonempty (MeridianMap L) := by
  obtain ⟨k,hk⟩ := pair_labelled disks hn hU e he
  obtain ⟨d⟩ := parallel_meridians n m
  exact ⟨d.transport k hk⟩

theorem geometry_of_pair (disks : FiniteDiskTheorem) (hn : 1 ≤ n) (hm : 0 < m)
    (hU : U.IsUnlink) (e : S (n+2) ≃ₜ S (n+2)) (he : e '' L.support = U.support) :
    (∃ d : MeridianMap L, Bijective (mapOfEq d.f d.base)) ∧
    (∀ b : L.Complement, ∃ u : FreeGroup (Fin m) ≃* FundamentalGroup L.Complement b,
      ∀ i, L.SmoothMeridian b i (u (FreeGroup.of i))) ∧
    L.HasSmoothMeridionalEpi ∧ CategoryOne L.Complement := by
  obtain ⟨d⟩ := pair_meridians disks hn hU e he
  obtain ⟨w⟩ := wedge_of_pair disks hm hU e he
  exact ⟨⟨d,d.isomorphism hn w⟩,d.smooth_basis hn w,
    (L.smoothEpi_iff hn).mpr d.meridian_epi,category_one_of_wedge hm w⟩

theorem meridian_basis (disks : FiniteDiskTheorem) (hn : 1 ≤ n) (hm : 0 < m)
    (hU : U.IsUnlink) (ht : L.TopologicallyIsotopic U) (b : L.Complement) :
    ∃ e : FreeGroup (Fin m) ≃* FundamentalGroup L.Complement b,
      ∀ i, L.SmoothMeridian b i (e (FreeGroup.of i)) := by
  obtain ⟨H,h⟩ := ht
  exact (geometry_of_pair disks hn hm hU (H.atTime 1) h).2.1 b

/-- Precisely the smooth sufficiency direction of the boundary-link theorem. -/
def BoundarySufficient : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ∀ L : Link n m, L.HasSmoothMeridionalEpi → L.IsBoundaryLink

theorem sufficient (sg : SmoothSmytheGutierrez) : BoundarySufficient :=
  fun hn hm L => (sg hn hm L).mpr

/-- Boundary-link conclusion in every positive sphere dimension. -/
theorem boundary_of_topological_unlink (sg : BoundarySufficient) (disks : FiniteDiskTheorem)
    (hn : 1 ≤ n) (hU : U.IsUnlink)
    (e : S (n+2) ≃ₜ S (n+2)) (he : e '' L.support = U.support) :
    L.IsBoundaryLink := by
  cases m with
  | zero => exact L.empty_unlink.boundary
  | succ m =>
    obtain ⟨d⟩ := pair_meridians disks hn hU e he
    exact sg hn (Nat.succ_pos m) L ((L.smoothEpi_iff hn).mpr d.meridian_epi)

theorem unlink_of_pair (sg : BoundarySufficient) (kom : KomatsuSufficient)
    (disks : FiniteDiskTheorem) (hn : 1 ≤ n) (hne : n ≠ 2) (hU : U.IsUnlink)
    (e : S (n+2) ≃ₜ S (n+2)) (he : e '' L.support = U.support) :
    L.IsUnlink := by
  cases m with
  | zero => exact L.empty_unlink
  | succ m =>
    exact kom hn hne (Nat.succ_pos m) L (boundary_of_topological_unlink sg disks hn hU e he)
      (category_one_of_pair disks (Nat.succ_pos m) hU e he)

theorem proposition_A_1 (sg : BoundarySufficient) (kom : KomatsuSufficient)
    (disks : FiniteDiskTheorem) (hn : 1 ≤ n) (hne : n ≠ 2)
    (hU : U.IsUnlink) (ht : L.TopologicallyIsotopic U) : L.SmoothlyIsotopic U := by
  obtain ⟨H,h⟩ := ht
  exact Link.isotopy_of_unlinks disks (unlink_of_pair sg kom disks hn hne hU (H.atTime 1) h) hU

end Brunnian.EdgeCover
