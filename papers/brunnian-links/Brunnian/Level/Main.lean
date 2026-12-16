module

public import Brunnian.Level.Boundary
public import Brunnian.Level.Relative

/-!
# The boundary-link conclusion from separated complex functions

The classical differential-topology hypotheses are scalar Sard
and the oriented regular level theorem.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Level
open Set Function Filter Topology Manifold Appendix
open scoped Manifold ContDiff

theorem boundary_of_sard (sard : ScalarSard) (level : OrientedRegularLevel)
    {n m : ℕ} {L : Link n m}
    (hn : 1 ≤ n) (F : Fin m → C(S (n+2),ℂ))
    (hs : ∀ i x, F i x = 0 → ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 (n+2)) 𝓘(ℝ,ℂ) ∞ (F i) y ∧
      Surjective (mvfderiv (𝓡 (n+2)) (F i) y))
    (hz : ∀ i x, F i x = 0 ↔ x ∈ L.component i)
    (sep : ∀ x i j, F i x ≠ 1 → F j x ≠ 1 → i = j) :
    L.IsBoundaryLink :=
  boundary (relative_of_sard sard) level hn F hs hz sep

end Brunnian.Level
