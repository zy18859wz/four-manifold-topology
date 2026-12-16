module

public import Brunnian.Framing.Projection
public import Brunnian.Framing.Regular
public import Brunnian.EdgeCover.Main
public import Brunnian.Level.Main

/-!
# Appendix A via disjoint regular fibers

The peripheral calculation and the extension over the tubes turn
the map to the rose into a family of separated complex coordinates.
The negative real rays, after relative regularization, give the
Seifert manifolds. Only then is corrected Komatsu used.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Framing
open Set Function Appendix EdgeCover Bouquet
open scoped ContinuousMap

/-- Product coordinates for links of spheres. In these dimensions
the oriented normal plane bundles are trivial by clutching
(Hatcher, Vector Bundles and K-Theory, Proposition 1.14). Apply
the smooth tubular neighborhood theorem and compress within
pairwise disjoint open sets. -/
def NormalCoordinates : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → n ≠ 2 → ∀ L : Link n m, ∃ T : AppendixTube.Tubes L, T.Smooth

variable {n m : ℕ} {L U : Link n m}

theorem regular_fibers (sard : Level.ScalarSard) (level : Level.OrientedRegularLevel)
    (hn : 1 ≤ n) (T : AppendixTube.Tubes L) (ht : T.Smooth) (g : C(T.X,Rose m))
    (p : ∀ i, (g.comp (T.face i)).Homotopic (project n i)) : L.IsBoundaryLink := by
  obtain ⟨F,hz,hsep,hF⟩ := T.functions g p
  exact Level.boundary_of_sard sard level hn F
    (fun i x hx => regular_near_link (coordinates ht) (hF i) ((hz i x).mp hx)) hz hsep

/-- The construction with specified product tubes also works when n = 2. -/
theorem boundary_with_tubes (cl : RoseUniqueness)
    (sard : Level.ScalarSard) (level : Level.OrientedRegularLevel)
    (hn : 1 ≤ n) (T : AppendixTube.Tubes L) (ht : T.Smooth)
    (d : MeridianMap L) (w : L.Complement ≃ₕ Wedge (clusterBase n m) (Fin m)) :
    L.IsBoundaryLink := by
  obtain ⟨R,hr,_,_,p⟩ := projections cl T ht d hn w
  exact regular_fibers sard level hn R hr (d.f.comp R.incl) p

theorem boundary_of_pair (disks : FiniteDiskTheorem) (tubes : NormalCoordinates)
    (cl : RoseUniqueness) (sard : Level.ScalarSard) (level : Level.OrientedRegularLevel)
    (hn : 1 ≤ n) (hne : n ≠ 2) (hU : U.IsUnlink)
    (e : S (n+2) ≃ₜ S (n+2)) (he : e '' L.support = U.support) :
    L.IsBoundaryLink := by
  cases m with
  | zero => exact L.empty_unlink.boundary
  | succ m =>
    obtain ⟨T,ht⟩ := tubes hn hne L
    obtain ⟨d⟩ := pair_meridians disks hn hU e he
    obtain ⟨w⟩ := wedge_of_pair disks (Nat.succ_pos m) hU e he
    exact boundary_with_tubes cl sard level hn T ht d w

theorem unlink_of_pair (disks : FiniteDiskTheorem) (tubes : NormalCoordinates)
    (cl : RoseUniqueness) (sard : Level.ScalarSard) (level : Level.OrientedRegularLevel)
    (kom : KomatsuSufficient) (hn : 1 ≤ n) (hne : n ≠ 2) (hU : U.IsUnlink)
    (e : S (n+2) ≃ₜ S (n+2)) (he : e '' L.support = U.support) :
    L.IsUnlink := by
  cases m with
  | zero => exact L.empty_unlink
  | succ m =>
    have b := boundary_of_pair disks tubes cl sard level hn hne hU e he
    exact kom hn hne (Nat.succ_pos m) L b (category_one_of_pair disks (Nat.succ_pos m) hU e he)

/-- Proposition A.1, with the direct regular-fiber construction. -/
theorem proposition_A_1 (disks : FiniteDiskTheorem) (tubes : NormalCoordinates)
    (cl : RoseUniqueness) (sard : Level.ScalarSard) (level : Level.OrientedRegularLevel)
    (kom : KomatsuSufficient) (hn : 1 ≤ n) (hne : n ≠ 2) (hU : U.IsUnlink)
    (ht : L.TopologicallyIsotopic U) : L.SmoothlyIsotopic U := by
  obtain ⟨H,h⟩ := ht
  have b := unlink_of_pair disks tubes cl sard level kom hn hne hU (H.atTime 1) h
  exact Link.isotopy_of_unlinks disks b hU

end Brunnian.Framing
