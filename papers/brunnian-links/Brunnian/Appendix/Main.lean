module

public import Brunnian.Appendix.Meridians
public import Brunnian.Appendix.Seifert

/-!
# Proposition A.1. Unlinking in other dimensions

A homeomorphism of pairs suffices. The classical boundary-link criterion
replaces the construction of the map to a bouquet and its transverse fibers.
Both directions of the two cited recognition theorems are used. Disjoint
spanning disks on the standard side first give the two *topological* tests.
After those tests have been transported separately to the unknown link,
the reverse implications supply smooth spanning disks there.
-/

@[expose] public section

namespace Brunnian.Appendix

/-- The characterization of smooth boundary links due to Smythe and Gutiérrez,
as stated in Sato, *Free coverings and modules of boundary links*, Lemma 1.1
and Hillman, *Algebraic Invariants of Links*, Theorem 1.5. -/
def SmytheGutierrez : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ∀ L : Link n m, L.IsBoundaryLink ↔ L.HasMeridionalEpi

/-- Komatsu, *Osaka J. Math.* 29 (1992), Thm. 1, **with the correction**
in 31 (1994), p. 487. Only smooth boundary links of positive component
count and sphere dimension other than two are included. -/
def Komatsu : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → n ≠ 2 → 1 ≤ m → ∀ L : Link n m, L.IsBoundaryLink →
    (L.IsUnlink ↔ CategoryOne L.Complement)

variable {n m : ℕ} {L U : Link n m}

/-- The boundary-link step is independent of Komatsu and holds also for
two-spheres. It uses the local meridians, not just an abstract group isomorphism. -/
theorem boundary_of_pair_homeomorphism (sg : SmytheGutierrez)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hU : U.IsBoundaryLink)
    (e : S (n + 2) ≃ₜ S (n + 2)) (he : e '' U.support = L.support) :
    L.IsBoundaryLink :=
  (sg hn hm L).mpr (Link.HasMeridionalEpi.transport e he hn ((sg hn hm U).mp hU))

/-- A stronger unlabelled version of the disk-bounding assertion.
Neither an orientation nor an isotopy class is specified for the homeomorphism. -/
theorem unlink_of_pair_homeomorphism (sg : SmytheGutierrez) (kom : Komatsu)
    (hn : 1 ≤ n) (hne : n ≠ 2) (hU : U.IsUnlink)
    (e : S (n + 2) ≃ₜ S (n + 2)) (he : e '' U.support = L.support) :
    L.IsUnlink := by
  cases m with
  | zero => exact L.empty_unlink
  | succ m =>
    have hm : 1 ≤ m + 1 := Nat.succ_pos m
    have bU := hU.boundary
    have bL := boundary_of_pair_homeomorphism sg hn hm bU e he
    have catU := (kom hn hne hm U bU).mp hU
    have catL := (categoryOne_iff (Link.complementHomeomorph e he)).mp catU
    exact (kom hn hne hm L bL).mpr catL

/-- Proposition A.1, including the empty link. The comparison unlink is any
fixed smooth link bounding disjoint embedded disks in the same round sphere. -/
theorem proposition_A_1 (sg : SmytheGutierrez) (kom : Komatsu) (disks : FiniteDiskTheorem)
    (hn : 1 ≤ n) (hne : n ≠ 2) (hU : U.IsUnlink) (ht : L.TopologicallyIsotopic U) :
    L.SmoothlyIsotopic U := by
  obtain ⟨H, h⟩ := ht
  have he : (H.atTime 1).symm '' U.support = L.support := by
    rw [← h, Set.image_image]
    simp
  have hL := unlink_of_pair_homeomorphism sg kom hn hne hU (H.atTime 1).symm he
  exact Link.isotopy_of_unlinks disks hL hU

end Brunnian.Appendix

