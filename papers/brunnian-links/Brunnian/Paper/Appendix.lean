module

public import Brunnian.Framing.Construction

/-!
# Proposition A.1

A homeomorphism of unlabelled pairs suffices. The empty case needs
neither a category calculation nor an application of Komatsu. The
nonempty case uses disjoint radial attachments in corrected frames.
-/

@[expose] public section
namespace Brunnian.Paper
open Appendix Framing Bouquet

variable {n m : ℕ} {L U : Appendix.Link n m}

theorem proposition_A_1 (disks : FiniteDiskTheorem) (tubes : NormalCoordinates)
    (cl : RoseUniqueness) (sard : Level.ScalarSard) (level : Level.OrientedRegularLevel)
    (kom : KomatsuSufficient) (hn : 1 ≤ n) (hne : n ≠ 2) (hU : U.IsUnlink)
    (ht : L.TopologicallyIsotopic U) : L.SmoothlyIsotopic U := by
  refine Appendix.Link.isotopy_of_unlinks disks ?_ hU
  cases m with
  | zero => exact L.empty_unlink
  | succ m =>
    obtain ⟨H,h⟩ := ht
    obtain ⟨T,ht⟩ := tubes hn hne L
    obtain ⟨_,cat,R,_,_,_,_,d,_,_,_,V,W,r,a,_,_,_⟩ :=
      seifert_construction disks cl sard level hn (Nat.succ_pos m) hU (H.atTime 1) h T ht
    exact kom hn hne (Nat.succ_pos m) L ⟨V,a.disjoint,a.boundary⟩ cat

end Brunnian.Paper
